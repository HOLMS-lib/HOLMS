(* ========================================================================= *)
(* Helper functions and tools for decisionp procedures.                      *)
(*                                                                           *)
(* (c) Copyright, Antonella Bilotta, Marco Maggesi,                          *)
(*                Cosimo Perini Brogi, Leonardo Quartini 2024.               *)
(* (c) Copyright, Antonella Bilotta, Marco Maggesi,                          *)
(*                Cosimo Perini Brogi 2025-2026.                             *)
(* ========================================================================= *)

needs "HOLMS/gen_completeness.ml";;

(* ------------------------------------------------------------------------- *)
(* OCaml procedure that returns a list of subformulas of a modal formula.    *)
(* ------------------------------------------------------------------------- *)

let modal_subformulas : term -> term list =
  let rec subform (acc:term list) (l:term list) : term list =
    match l with
    | [] -> setify acc
    | tm :: l ->
      match tm with
      | Var(_, Tyapp("form",_))
      | Const("True",_)
      | Const("False",_)
          -> subform acc l
      | Comb(Const("Atom",_), _)
          -> subform acc l
      | Comb(Const("Not",_), arg)
      | Comb(Const("Box",_), arg)
          -> subform (arg :: acc) (arg :: l)
      | Comb(Comb(Const("&&",_), arg1), arg2)
      | Comb(Comb(Const("||",_), arg1), arg2)
      | Comb(Comb(Const("-->",_), arg1), arg2)
      | Comb(Comb(Const("<->",_), arg1), arg2)
          -> subform (arg1 :: arg2 :: acc) (arg1 :: arg2 :: l)
      | _ -> failwith ("modal_subformulas "^string_of_term tm) in
  fun tm -> subform [] [tm];;

(* Examples: *)
(*
modal_subformulas `Box (Atom a) && Not (Atom a --> True)`;;
modal_subformulas `Box a && Not (a --> True)`;;
*)

let count_modal_subformulas fm =
  1 + length (modal_subformulas fm);;

(* ------------------------------------------------------------------------- *)
(* Tactic that counts the number of worlds in the context.                   *)
(* Assumes that worlds are free variables of type `:num`.                    *)
(* ------------------------------------------------------------------------- *)

let modal_worlds : term -> term list =
  let num_ty = `:num` in
  let isworld = check ((=) num_ty o snd o dest_var) in
  fun tm -> setify (mapfilter isworld (frees tm));;

let ctx_num_worlds : goal -> int =
  let mk_ctx (asl,w) = itlist (curry mk_imp o concl o snd) asl w in
  fun gl ->
    let m = length (modal_worlds (mk_ctx gl)) in
    m;;

let CHECK_NUM_WORLD_TAC : int -> tactic =
  fun n gl ->
    let m = ctx_num_worlds gl in
    report (string_of_int m^" worlds");
    let tac = if m >= n then FAIL_TAC "CHECK_NUM_WORLD_TAC" else ALL_TAC in
    tac gl;;

(* ------------------------------------------------------------------------- *)
(* Lemmata.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HOLDS_NNFC_UNFOLD = prove
 (`(!V w:W. ~holds (W,R) V False w) /\
   (!V w. holds (W,R) V True w) /\
   (!V s w. holds (W,R) V (Atom s) w <=> V s w) /\
   (!V p w. holds (W,R) V (Not p) w <=> ~holds (W,R) V p w) /\
   (!p V q w.
      holds (W,R) V (p && q) w <=> holds (W,R) V p w /\ holds (W,R) V q w) /\
   (!p V q w.
      holds (W,R) V (p || q) w <=> holds (W,R) V p w \/ holds (W,R) V q w) /\
   (!p V q w.
      holds (W,R) V (p --> q) w <=>
      ~holds (W,R) V p w \/ holds (W,R) V q w) /\
   (!p V q w.
      holds (W,R) V (p <-> q) w <=>
      (holds (W,R) V p w \/ ~holds (W,R) V q w) /\
      (~holds (W,R) V p w \/ holds (W,R) V q w))`,
  REWRITE_TAC[holds] THEN MESON_TAC[]);;

let HOLDS_LEFT_BOX = prove
 (`!W:W->bool R.
     (!x y. R x y ==> x IN W /\ y IN W)
     ==> !w w' p. R w w' /\ holds (W,R) V (Box p) w ==> holds (W,R) V p w'`,
  REWRITE_TAC[holds] THEN MESON_TAC[]);;

let HOLDS_RIGHT_BOX = prove
 (`!W:W->bool R p w.
     w IN W /\
     (!y. y IN W /\ R w y ==> holds (W,R) V p y)
     ==> holds (W,R) V (Box p) w`,
  REWRITE_TAC[holds] THEN MESON_TAC[]);;

let HOLDS_RIGHT_BOX_ALT = prove
 (`!W:W->bool R Q p w.
     w IN W /\
     (!y. y IN W /\ R w y ==> holds (W,R) V p y \/ Q)
     ==> holds (W,R) V (Box p) w \/ Q`,
  MESON_TAC[HOLDS_RIGHT_BOX]);;

(* ------------------------------------------------------------------------- *)
(* What a goal says about the truth of a formula.                            *)
(* ------------------------------------------------------------------------- *)

(* known_holds gl b p x: the goal gl says that `p` has truth value b at `x`.
   Assumptions are true and the disjuncts of the conclusion are false.  The
   proof search replaces formulas by their subformulas, hence the recursion. *)
let known_holds : goal -> bool -> term -> term -> bool =
  (* The search unfolds `holds (W,R) V (Atom s) x` to `V s x`. *)
  let is_mark p x = function
      Comb(Comb(Comb(Comb(Const("holds",_),_),_),q),y) -> q = p && y = x
    | Comb(Comb(Var("V",_),s),y) ->
        y = x && (match p with Comb(Const("Atom",_),t) -> t = s | _ -> false)
    | _ -> false in
  fun (asl,w) ->
    let hyps = map (concl o snd) asl
    and disjs = striplist dest_disj w in
    let rec known b p x =
      exists (is_mark p x) (if b then hyps else disjs) ||
      match p with
      | Const("True",_) -> b
      | Const("False",_) -> not b
      | Comb(Const("Not",_),q) -> known (not b) q x
      | Comb(Comb(Const("&&",_),q),r) ->
          if b then known b q x && known b r x
          else known b q x || known b r x
      | Comb(Comb(Const("||",_),q),r) ->
          if b then known b q x || known b r x
          else known b q x && known b r x
      | Comb(Comb(Const("-->",_),q),r) ->
          if b then known (not b) q x || known b r x
          else known (not b) q x && known b r x
      | Comb(Comb(Const("<->",_),q),r) ->
          known true q x && known b r x ||
          known false q x && known (not b) r x
      | Comb(Const("Box",_),q) ->
          let refutes = function
              Comb(Comb(Var("R",_),u),y) -> u = x && known false q y
            | _ -> false in
          not b && exists refutes hyps
      | _ -> false in
    known;;

(* ------------------------------------------------------------------------- *)
(* Additional theorem-tactics.                                               *)
(* ------------------------------------------------------------------------- *)

let DISCARD_TAC : thm_tactic =
  let truth_tm = concl TRUTH in
  fun th ->
    let tm = concl th in
    if tm = truth_tm then ALL_TAC else
    fun (asl,w as g) ->
      if exists (fun a -> aconv tm (concl(snd a))) asl then ALL_TAC g
      else failwith "DISCARD_TAC: not already present";;

(* Discards a formula, or the negation of a formula, if the goal already says
   that it is true. *)
let DISCARD_KNOWN_TAC : thm_tactic =
  fun th gl ->
    let b,tm = try false,dest_neg(concl th) with Failure _ -> true,concl th in
    match tm with
      Comb(Comb(Comb(Comb(Const("holds",_),_),_),p),x)
        when known_holds gl b p x -> ALL_TAC gl
    | _ -> failwith "DISCARD_KNOWN_TAC: not already known";;

let NEG_RIGHT_TAC (k:thm_tactic) : tactic =
  let pth = MESON []
    `((~P \/ Q) <=> (P ==> Q)) /\
     (~P <=> (P ==> F))` in
  GEN_REWRITE_TAC I [pth] THEN DISCH_THEN k;;

let NEG_LEFT_TAC : thm_tactic =
  let pth = MESON [] `~P ==> (P \/ Q) ==> Q` in
  MATCH_MP_TAC o MATCH_MP pth;;

let NEG_CONTR_TAC : thm_tactic =
  let pth = MESON [] `~P ==> P ==> Q` in
  fun th -> MATCH_MP_TAC (MATCH_MP pth th) THEN
            FIRST_X_ASSUM MATCH_ACCEPT_TAC;;

let SIMP_CLAUSE_TAC:thm_tactic =
  fun th -> GEN_REWRITE_TAC DEPTH_CONV [th; OR_CLAUSES; NOT_CLAUSES];;

(* TODO: Ottimizzare? *)
(* TRIVIAL_ASSUME_TAC: Takes a literal l and:
   - if l = F or the negation of an assumption, close the goal;
   - if l = T or an assumption or already known, discard it;
   - fails otherwise.
*)
let TRIVIAL_ASSUME_TAC:thm_tactic =
  fun th -> MAPFILTER_FIRST ((|>) th)
              [CONTR_TAC; DISCARD_TAC; NEG_CONTR_TAC; DISCARD_KNOWN_TAC];;

(* ASSUME_LITERAL_TAC: Takes a literal l and:
   - if l is positive, assume it with label s
   - if l is negative, put its opposite in disjunction in the conclusion.
*)
let ASSUME_LITERAL_TAC (s:string) : thm_tactic =
  let label_tac = LABEL_TAC s in
  fun th -> try NEG_LEFT_TAC th with Failure _ -> label_tac th;;

(* ------------------------------------------------------------------------- *)
(* Additional tacticals.                                                     *)
(* ------------------------------------------------------------------------- *)

(* RULE_THEN rule ttac : thm_tactic *)
(* Applies rule on the theorem then passes it to the continuation tactic. *)
let RULE_THEN (rule : thm -> thm) : thm_tactical = fun ttac th ->
  ttac (rule th);;

(* GEN_REWRITE_THEN : conv -> thm list -> thm_tactic *)
(* Uses GEN_REWRITE and passes it to the continuation tactic. *)
let GEN_REWRITE_THEN conv thl = RULE_THEN (GEN_REWRITE_RULE conv thl);;

(* RES_THEN ttac imp : thm_tactic *)
(* Instantiate the antecedent of imp with one of the assumption of the goal
   then pass it to the continuation tactic.
   Fails only if imp is not an implicative theorem. *)
let RES_THEN : thm_tactical = fun ttac imp ->
  let m = try MATCH_MP imp
          with Failure _ -> failwith "RES_THEN: Not implicative." in
  ASSUM_LIST (fun asl -> EVERY (mapfilter (ttac o m) asl));;

(* REPEAT_UNTIL_STUCK : tactic -> tactic *)
(* Like REPEAT, but stops at the first goal on which the tactic fails: the
   goals that follow are left as they are. *)
let REPEAT_UNTIL_STUCK (tac : tactic) : tactic = fun gl ->
  let stuck = ref false in
  let rec loop gl =
    if !stuck then ALL_TAC gl else
    match (try Some(tac gl) with Failure _ -> None) with
      Some gst -> (K gst THEN loop) gl
    | None -> (stuck := true; ALL_TAC gl) in
  loop gl;;

(* ------------------------------------------------------------------------- *)
(* Saturation machinery.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The search may derive `holds (W,R) V p y` several times for the same `p`
   and `y`: from two true boxes, or from two worlds that see `y`.  Unfolding
   it again would split the goal again, with no new information. *)
let HOLMS_STRIP_THEN (thl : thm list) : thm_tactical =
  let RW_TAC = GEN_REWRITE_THEN I thl in
  let NEW_RW_TAC ttac th = DISCARD_KNOWN_TAC th ORELSE RW_TAC ttac th in
  FIRST_TCL[CONJUNCTS_THEN;
            DISJ_CASES_THEN;
            CHOOSE_THEN;
            RES_THEN;
            NEW_RW_TAC];;

(* HOLMS_SATURATE_TAC : thm list -> thm_tactic *)
(* Main recursive saturation tactic.  Never fails. *)
let rec HOLMS_SATURATE_TAC =
  let REPEAT_STRIP_THEN = REPEAT_TCL (HOLMS_STRIP_THEN[HOLDS_NNFC_UNFOLD]) in
  fun thl ->
    REPEAT_STRIP_THEN
    (fun th -> TRIVIAL_ASSUME_TAC th ORELSE
               (SIMP_CLAUSE_TAC th THEN
                ASSUME_LITERAL_TAC "sat" th THEN
                ASM_ANTE_RES_THEN thl (HOLMS_SATURATE_TAC thl) th));;

(* ------------------------------------------------------------------------- *)
(* Tactics for right rules.                                                  *)
(* ------------------------------------------------------------------------- *)

let MATCH_BOX_RIGHT_TAC : tactic =
  let HOLDS_RIGHT_BOX_NUM = prove
   (`!p w:num.
       w IN W /\
       (!y. y IN W /\ R w y ==> holds (W,R) V p y)
       ==> holds (W,R) V (Box p) w`,
    MATCH_ACCEPT_TAC HOLDS_RIGHT_BOX)
  and HOLDS_RIGHT_BOX_ALT_NUM = prove
   (`!Q p w:num.
       w IN W /\
       (!y. y IN W /\ R w y ==> holds (W,R) V p y \/ Q)
       ==> holds (W,R) V (Box p) w \/ Q`,
    MATCH_ACCEPT_TAC HOLDS_RIGHT_BOX_ALT) in
  (MATCH_MP_TAC HOLDS_RIGHT_BOX_NUM ORELSE
   MATCH_MP_TAC HOLDS_RIGHT_BOX_ALT_NUM) THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; GEN_TAC];;

(* TODO: Si può semplificare ptac (?ridurre a SATURATE_TAC?) *)
let BOX_RIGHT_THEN : (tactic * thm_tactic) -> int -> tactic =
  fun (MATCH_BOX_RIGHT_TAC,SATURATE_TAC) ->
    fun n -> CHECK_NUM_WORLD_TAC n THEN
             MATCH_BOX_RIGHT_TAC THEN DISCH_THEN SATURATE_TAC

let HOLMS_RIGHT_TAC (SATURATE_TAC : thm_tactic) : tactic =
  PURE_ASM_REWRITE_TAC[HOLDS_NNFC_UNFOLD;
                       AND_CLAUSES; OR_CLAUSES; NOT_CLAUSES] THEN
  CONV_TAC (NNFC_CONV THENC CNF_CONV) THEN
  REPEAT CONJ_TAC THEN
  (* TODO: TRY è superfluo(?) *)
  TRY (NEG_RIGHT_TAC SATURATE_TAC);;

(* ------------------------------------------------------------------------- *)
(* Helper functions.                                                         *)
(* ------------------------------------------------------------------------- *)

let dest_box = function
    Comb(Const("Box",_),tm) -> tm
  | _ -> failwith "dest_box";;

let dest_holds = function
    Comb(Comb(Comb(Comb(Const("holds",_),_),_),tm),_) -> tm
  | _ -> failwith "dest_holds";;

(* ------------------------------------------------------------------------- *)
(* Sorting clauses.                                                          *)
(* ------------------------------------------------------------------------- *)

let holds_rank tm =
  try 0,dest_holds(dest_neg tm) with Failure _ ->
  try let x = dest_holds tm in
      try 1,dest_box x with Failure _ -> 2,x
  with Failure _ -> 3,tm;; (* This case should never occur in practice. *)

(* Must be a total order, otherwise we may have loops in the main tactic. *)
let holds_lt tm1 tm2 =
  let c1 = compare tm1 tm2 in
  if c1 = 0 then false else
  let r1,x1 = holds_rank tm1
  and r2,x2 = holds_rank tm2 in
  if r1 <> r2 then r1 < r2 else
  let c2 = compare x1 x2 in
  if c2 = 0 then c1 > 0 else
  if free_in x1 x2 then true else
  if free_in x2 x1 then false else
  c2 > 0;;

let SORT_BOX_CONV : conv =
  let f = list_mk_disj o uniq o mergesort holds_lt o striplist dest_disj in
  fun tm -> DISJ_ACI_RULE (mk_eq(tm,f tm));;

let SORT_BOX_TAC : tactic = CONV_TAC SORT_BOX_CONV;;

(* ------------------------------------------------------------------------- *)
(* Loop check for K4, S4, B and S5.                                          *)
(*                                                                           *)
(* In K4 and S4 a true box is passed on from world to world, and each new    *)
(* world may require another one, without end.  But a new world is not       *)
(* always necessary.  At a given stage of the search, say that:              *)
(* - a world receives `p` if it is seen by a world where `Box p` is true;    *)
(* - a world sends what a new successor would receive, namely `p` for each   *)
(*   `Box p` that is true there, and all that it has received.               *)
(* Let `Box p` be false at `x`.  A world `y` can be its witness if `p` is    *)
(* false at `y` and `y` has received all that `x` sends.  In this case no    *)
(* new world is created: the countermodel gets an edge from `x` to `y`,      *)
(* which makes `Box p` false and leaves true the boxes that are true at `x`. *)
(*                                                                           *)
(* Hence the search creates at most one world for each pair made of `p` and  *)
(* of what `x` sends.  There are finitely many pairs, so it terminates.      *)
(*                                                                           *)
(* In B and S5 too a new world may require another one, without end.  Here   *)
(* it is enough to look for a witness among the successors of `x`, and no    *)
(* edge is added.  In S5 all the worlds see each other, so the search        *)
(* creates at most one world for each box.  In B the formulas get simpler at *)
(* each step away from the first world.  So the search terminates.           *)
(* ------------------------------------------------------------------------- *)

let dest_edge = function
    Comb(Comb(Var("R",_),x),y) -> x,y
  | _ -> failwith "dest_edge";;

(* `holds (W,R) V (Box p) x` to p,x *)
let dest_holds_box = function
    Comb(Comb(Comb(Comb(Const("holds",_),_),_),Comb(Const("Box",_),p)),x) -> p,x
  | _ -> failwith "dest_holds_box";;

let is_holds_box : term -> bool = can dest_holds_box;;

(* box_witness loops gl `holds (W,R) V (Box p) x`: takes a false box of the
   goal gl and returns the pair x,y where y is a witness among the successors
   of x or, if loops is true, among all the worlds of gl.  Fails if there is no
   such witness. *)
let box_witness : bool -> goal -> term -> term * term =
  let dest_world = function
      Comb(Comb(Const("IN",_),x),Var("W",_)) -> x
    | _ -> failwith "dest_world" in
  fun loops (asl,_ as gl) ->
    let hyps = map (concl o snd) asl in
    let worlds = mapfilter dest_world hyps
    and edges = mapfilter dest_edge hyps
    and boxes = mapfilter dest_holds_box hyps
    and is_false = known_holds gl false in
    let boxes_at x =
      mapfilter (fun (p,u) -> if u = x then p else fail()) boxes in
    let received y =
      flat (mapfilter (fun (x,u) -> if u = y then boxes_at x else fail())
                      edges) in
    fun tm ->
      let p,x = dest_holds_box tm in
      let sent = boxes_at x @ received x in
      let succ,others = partition (fun y -> mem (x,y) edges) worlds in
      (* A successor of `x` has already received all that `x` sends. *)
      x, try find (is_false p) succ with Failure _ when loops ->
         find (fun y -> is_false p y && subset sent (received y)) others;;

let successor_witness = box_witness false
and loop_witness = box_witness true;;

(* The edges that the loop check adds to a goal, closed under transitivity.
   There are none if some false box has no witness, or if every witness is
   already a successor, as in B and S5. *)
let loop_edges : goal -> term list =
  let mk_edge = uncurry (mk_binop `R:num->num->bool`) in
  (* The relation is transitive, and remains so. *)
  let add_edge (x,y) edges =
    let before = map fst (filter ((=) x o snd) edges)
    and after = map snd (filter ((=) y o fst) edges) in
    union (allpairs (fun u v -> u,v) (x::before) (y::after)) edges in
  fun (asl,w) as gl ->
    let edges = mapfilter (dest_edge o concl o snd) asl
    and boxes = filter is_holds_box (striplist dest_disj w) in
    let loops = try map (loop_witness gl) boxes with Failure _ -> [] in
    let new_edges = itlist add_edge (subtract loops edges) edges in
    map mk_edge (subtract new_edges edges);;

(* Moves to the front the first false box that needs a new world.  Fails if
   there are none: then the goal describes a countermodel. *)
let CHECK_WITNESS_TAC (witness : goal -> term -> term * term) : tactic =
  fun (_,w) as gl ->
    let l = striplist dest_disj w
    and has_witness = can (witness gl) in
    let tm = try find (fun tm -> is_holds_box tm && not (has_witness tm)) l
             with Failure _ -> failwith "CHECK_WITNESS_TAC: nothing to do" in
    if tm = hd l then ALL_TAC gl else
    let w' = list_mk_disj (tm :: subtract l [tm]) in
    CONV_TAC (K (DISJ_ACI_RULE (mk_eq(w,w')))) gl;;

(* For B and S5. *)
let MATCH_BOX_RIGHT_SUCC_TAC : tactic =
  CHECK_WITNESS_TAC successor_witness THEN MATCH_BOX_RIGHT_TAC;;

(* For K4 and S4. *)
let MATCH_BOX_RIGHT_LOOP_TAC : tactic =
  CHECK_WITNESS_TAC loop_witness THEN MATCH_BOX_RIGHT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The work horse of the tactic.                                             *)
(* ------------------------------------------------------------------------- *)

(* TODO: Cosa mettere in coda a intro_tac?  Forse SATURATE_TAC? *)
let HOLMS_PREPARE_TAC : thm_tactic =
  let rewr_tac = REWRITE_TAC[diam_DEF; dotbox_DEF]
  and intro_tac = INTRO_TAC "![W] [R]; frame; ![V] [w]" THEN STRIP_TAC in
  fun compl_thm ->
    REPEAT GEN_TAC THEN REPEAT (CONV_TAC let_CONV) THEN REPEAT GEN_TAC THEN
    rewr_tac THEN MATCH_MP_TAC compl_thm THEN
    intro_tac THEN REPEAT GEN_TAC;;

let HOLMS_STEP_TAC (MATCH_BOX_RIGHT_TAC,SATURATE_TAC) : int -> tactic =
  let box_right_tac = BOX_RIGHT_THEN (MATCH_BOX_RIGHT_TAC,SATURATE_TAC)
  and right_tac = HOLMS_RIGHT_TAC SATURATE_TAC in
  fun n -> (FIRST o map CHANGED_TAC)
             [right_tac;
              SORT_BOX_TAC THEN box_right_tac n];;

(* The first goal on which the search is stuck describes a countermodel, so
   there is no need to explore the others. *)
let INNER_HOLMS_TAC (MATCH_BOX_RIGHT_TAC,SATURATE_TAC) : int -> tactic =
  let STEP_TAC = HOLMS_STEP_TAC (MATCH_BOX_RIGHT_TAC,SATURATE_TAC) in
  fun  (n : int) -> REPEAT_UNTIL_STUCK (STEP_TAC n);;

(* ------------------------------------------------------------------------- *)
(* Top-level invocation.                                                     *)
(* ------------------------------------------------------------------------- *)

(* TODO: Move elsewhere *)
let TOP_HOLMS_TAC MATCH_BOX_RIGHT_TAC (compl_thm : thm) (rules : thm list) : int -> tactic =
  let PREPARE_TAC = HOLMS_PREPARE_TAC compl_thm
  and SATURATE_TAC = HOLMS_SATURATE_TAC rules in
  let INNER_TAC = INNER_HOLMS_TAC (MATCH_BOX_RIGHT_TAC,SATURATE_TAC) in
  fun (n : int) ->
    PREPARE_TAC THEN INNER_TAC n;;

let GEN_HOLMS_TAC MATCH_BOX_RIGHT_TAC (compl_thm : thm) (rules : thm list) : tactic =
  let TOP_TAC = TOP_HOLMS_TAC MATCH_BOX_RIGHT_TAC compl_thm rules in
  fun (_,w) as gl ->
    let fm = rand (snd (strip_forall w)) in
    let n = count_modal_subformulas fm in
    (* 2^62 is too large for the integers of OCaml. *)
    TOP_TAC (if n < 62 then int_pow 2 n else max_int) gl;;

(* ------------------------------------------------------------------------- *)
(* Dispatch mechanism.                                                       *)
(* Define HOLMS_TAC, HOLMS_RULE and HOLMS_BUILD_COUNTERMODEL.                *)
(* ------------------------------------------------------------------------- *)

let holms_decid_tactics : (term * tactic) list ref = ref [];;
(*
  [`{}:form->bool`,K_TAC;
   `T_AX`,T_TAC;
   `K4_AX`,K4_TAC;
   `GL_AX`,GL_TAC];;
*)

let holms_register_tactic (tm : term) (tac : tactic) : unit =
  holms_decid_tactics := (tm,tac) :: !holms_decid_tactics;;

let get_holms_tactic (tm : term) : tactic =
  assoc tm !holms_decid_tactics;;

let holms_dispatch_tac : term -> tactic =
  let ptm = `[S . H |~ p]` in
  let _,[tmS;_;_] = strip_comb ptm in
  fun tm ->
    let inst = term_match [] ptm tm in
    let tm_ax = instantiate inst tmS in
    get_holms_tactic tm_ax ;;

(* Example: *)
(* holms_dispatch `[K4_AX . {} |~ Box a --> a]`;; *)

let HOLMS_DISPATCH_TAC : tactic =
  fun (asl,w) as gl -> holms_dispatch_tac w gl;;

let HOLMS_PROOF_SEARCH_TAC : tactic =
  REPEAT (GEN_TAC ORELSE CONV_TAC (CHANGED_CONV let_CONV)) THEN
  REWRITE_TAC[diam_DEF; dotbox_DEF] THEN HOLMS_DISPATCH_TAC;;

(* ------------------------------------------------------------------------- *)
(* User friendly tactics: prove the goal or generate a countermode.          *)
(* ------------------------------------------------------------------------- *)

let the_HOLMS_countermodel : term ref = ref `no_countermodel:bool`;;

let is_holds_literal : term -> bool =
  let is_holds_const = function Const("holds",_) -> true | _ -> false in
  let is_holds_atom = is_holds_const o fst o strip_comb in
  fun tm -> try is_holds_atom (dest_neg tm)
            with Failure _ -> is_holds_atom  tm;;

let HOLMS_COLLECT_COUNTERMODEL : tactic =
  let negate tm = try dest_neg tm
                  with Failure _ -> mk_neg tm in
  fun (asl,w) as gl ->
    let pos_lits = map (concl o snd) asl
    and neg_lits = map negate (striplist dest_disj w) in
    (* let l = filter (not o is_holds_literal) (pos_lits @ neg_lits) in *)
    (* The edges are those added by the loop check for K4 and S4. *)
    let l = pos_lits @ neg_lits @ loop_edges gl in
    the_HOLMS_countermodel := end_itlist (curry mk_conj) l;
    failwith "Countermodel stored in reference the_HOLMS_countermodel.";;

let HOLMS_TAC : tactic =
  HOLMS_PROOF_SEARCH_TAC THEN HOLMS_COLLECT_COUNTERMODEL;;

let HOLMS_RULE (tm : term) : thm =
  prove(tm,HOLMS_TAC);;

let HOLMS_BUILD_COUNTERMODEL tm =
  let proved = try ignore (HOLMS_RULE tm); true
               with Failure _ -> false in
  if proved then failwith "There is no countermodel." else
  let th = REWRITE_CONV [] !the_HOLMS_countermodel in
  rhs (concl th);;
