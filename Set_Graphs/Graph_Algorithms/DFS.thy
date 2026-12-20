(*
  Author: Mohammad Abdulaziz
*)

theory DFS
  imports DFS_Skeleton
begin

provenance ai_human

text \<open>Reachability DFS as a self-contained instance of the generic DFS skeleton. The state extends
the skeleton spine (stack/seen) with a return slot. The callbacks only write that slot, so the
generic recursion, termination and structural invariants apply. We re-derive the reachability
invariants and correctness theorems directly against the skeleton (definition and theorem names
mirror the original DFS development).\<close>

section\<open>Depth-First Search (skeleton instance)\<close>

subsection \<open>The program state\<close>

datatype return = Reachable | NotReachable

record ('ver, 'vset) DFS_state = "('ver, 'vset) DFS_skel_state" +
  return :: return

subsection \<open>\emph{locale} for fixing data structures and their implemenations\<close>

text \<open>The search spine (stack/seen recursion), termination, and the generic structural invariants
are inherited from the DFS skeleton; this instance only adds the @{typ return} slot and its
reachability semantics via the callbacks.\<close>

locale DFS =
  Graph: Pair_Graph_Specs where lookup = lookup +
 set_ops: Set2 vset_empty vset_delete _ t_set vset_inv insert
for lookup :: "'adjmap \<Rightarrow> 'v \<Rightarrow> 'vset option" +
fixes G::"'adjmap" and s::"'v" and t::"'v"
begin

abbreviation "neighbourhood' \<equiv> Graph.neighbourhood G"
notation "neighbourhood'" ("\<N>\<^sub>G _" 100)

lemma subtract_from_empty:
"vset_inv A \<Longrightarrow> \<emptyset>\<^sub>N -\<^sub>G A = \<emptyset>\<^sub>N"
  using Graph.vset.emptyD(4) Graph.vset.set.invar_empty Graph.vset.set.set_empty empty_Diff
      set_ops.invar_diff set_ops.set_diff
  by force

subsection \<open>Semantics via the skeleton callbacks (the DFS while-loop body)\<close>

text \<open>Where the original DFS used the function package to model the while-loop, here the loop
body is fixed by the skeleton and the per-algorithm behaviour is supplied through the four
callbacks below (they only touch the @{term return} slot).\<close>

definition "reach_found (st::('v,'vset) DFS_state) =
   (case stack st of [] \<Rightarrow> False | v # _ \<Rightarrow> v = t)"

definition "reach_on_found (st::('v,'vset) DFS_state) = (st \<lparr>return := Reachable\<rparr>)"

definition "reach_on_empty (st::('v,'vset) DFS_state) = (st \<lparr>return := NotReachable\<rparr>)"

definition "reach_on_backtrack v (st::('v,'vset) DFS_state) = st"

definition "initial_state = \<lparr>stack = [s], seen = insert s \<emptyset>\<^sub>N, return = NotReachable\<rparr>"

definition "DFS_axioms =
  (Graph.graph_inv G \<and> Graph.finite_graph G \<and> Graph.finite_vsets G \<and> s \<in> dVs (Graph.digraph_abs G))"

sublocale reach: DFS_skel
  where lookup = lookup and G = G and s = s
    and found = reach_found and on_found = reach_on_found
    and on_empty = reach_on_empty and on_backtrack = reach_on_backtrack
  by unfold_locales

abbreviation "DFS_reach \<equiv> reach.DFS_skel"
abbreviation "DFS_reach_impl \<equiv> reach.DFS_skel_impl"

end

locale DFS_thms = DFS +
  assumes DFS_axioms: DFS_axioms
begin

lemma spine_preservation:
  "stack (reach_on_found st) = stack st" "seen (reach_on_found st) = seen st"
  "stack (reach_on_empty st) = stack st" "seen (reach_on_empty st) = seen st"
  "stack (reach_on_backtrack v st) = stack st" "seen (reach_on_backtrack v st) = seen st"
  by (auto simp: reach_on_found_def reach_on_empty_def reach_on_backtrack_def)

sublocale reach: DFS_skel_thms
  where lookup = lookup and G = G and s = s
    and found = reach_found and on_found = reach_on_found
    and on_empty = reach_on_empty and on_backtrack = reach_on_backtrack
  using DFS_axioms
  by (unfold_locales)
     (auto simp: reach.DFS_skel_axioms_def DFS_axioms_def
                 reach_on_found_def reach_on_empty_def reach_on_backtrack_def)

text \<open>Unfolding of the skeleton updates for the reachability state.\<close>
lemma upd1_unfold:
  "stack (reach.DFS_skel_upd1 st) = sel ((\<N>\<^sub>G (hd (stack st))) -\<^sub>G seen st) # stack st"
  "seen (reach.DFS_skel_upd1 st) = insert (sel ((\<N>\<^sub>G (hd (stack st))) -\<^sub>G seen st)) (seen st)"
  "return (reach.DFS_skel_upd1 st) = return st"
  by (auto simp: reach.DFS_skel_upd1_def Let_def)

lemma upd2_unfold:
  "stack (reach.DFS_skel_upd2 st) = tl (stack st)"
  "seen (reach.DFS_skel_upd2 st) = seen st"
  "return (reach.DFS_skel_upd2 st) = return st"
  by (auto simp: reach.DFS_skel_upd2_def reach_on_backtrack_def)

lemma ret1_unfold:
  "stack (reach.DFS_skel_ret1 st) = stack st"
  "seen (reach.DFS_skel_ret1 st) = seen st"
  "return (reach.DFS_skel_ret1 st) = NotReachable"
  by (auto simp: reach.DFS_skel_ret1_def reach_on_empty_def)

lemma ret2_unfold:
  "stack (reach.DFS_skel_ret2 st) = stack st"
  "seen (reach.DFS_skel_ret2 st) = seen st"
  "return (reach.DFS_skel_ret2 st) = Reachable"
  by (auto simp: reach.DFS_skel_ret2_def reach_on_found_def)

text \<open>The skeleton's guards, re-expressed for reachability. found = (head is the target).\<close>
lemma found_unfold:
  "stack st = v # stack_tl \<Longrightarrow> reach_found st = (v = t)"
  by (auto simp: reach_found_def)

text \<open>Structural invariant: rev stack is a walk.\<close>
abbreviation "invar_2 \<equiv> reach.invar_2"

abbreviation "invar_s_in_stack \<equiv> reach.invar_s_in_stack"

definition "invar_visited_through_seen dfs_state =
    (\<forall>v \<in> t_set (seen dfs_state).
       (\<forall>p. Vwalk.vwalk_bet (Graph.digraph_abs G) v p t \<and> distinct p \<longrightarrow> (set p \<inter> set (stack dfs_state) \<noteq> {})))"

definition "state_rel_1 dfs_state_1 dfs_state_2
              = ( t_set (seen dfs_state_1) \<subseteq> t_set (seen dfs_state_2))"

context
includes set_ops.automation2 and Graph.adjmap.automation and Graph.vset.set.automation
begin

lemma initial_invars[simp,intro]:
  "reach.invar_1 initial_state"
  "reach.invar_seen_stack initial_state"
  using DFS_axioms
  by (auto simp: reach.invar_1_def reach.invar_seen_stack_def initial_state_def DFS_axioms_def)

lemma initial_dom: "reach.DFS_skel_dom initial_state"
  by (intro reach.DFS_skel_terminates initial_invars)

subsection \<open>invar_visited_through_seen\<close>

lemma invar_visited_through_seen_props[elim!]:
   "invar_visited_through_seen dfs_state \<Longrightarrow>
     (\<lbrakk>\<And>v p. \<lbrakk>v \<in> t_set (seen dfs_state);
              (Vwalk.vwalk_bet (Graph.digraph_abs G) v p t); distinct p \<rbrakk> \<Longrightarrow>
              set p \<inter> set (stack dfs_state) \<noteq> {}\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P "
  by (auto simp: invar_visited_through_seen_def)

lemma invar_visited_through_seen_intro[invar_props_intros]:
  "\<lbrakk>\<And>v p. \<lbrakk>v \<in> t_set (seen dfs_state);
           (Vwalk.vwalk_bet (Graph.digraph_abs G) v p t); distinct p\<rbrakk> \<Longrightarrow>
           set p \<inter> set (stack dfs_state) \<noteq> {}\<rbrakk> \<Longrightarrow> invar_visited_through_seen dfs_state"
  by (auto simp: invar_visited_through_seen_def)

definition "invar_t_pos dfs_state = (t \<notin> t_set (seen dfs_state) \<or> t \<in> set (stack dfs_state))"

lemma invar_t_pos_props[invar_props_elims]:
  "invar_t_pos dfs_state \<Longrightarrow>
    (\<lbrakk>t \<notin> t_set (seen dfs_state) \<or> t \<in> set (stack dfs_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_t_pos_def)

lemma invar_t_pos_intro[invar_props_intros]:
  "\<lbrakk>t \<notin> t_set (seen dfs_state) \<or> t \<in> set (stack dfs_state)\<rbrakk> \<Longrightarrow> invar_t_pos dfs_state"
  by (auto simp: invar_t_pos_def)

lemma invar_t_pos_holds_1[invar_holds_intros]:
  assumes "reach.DFS_skel_call_1_conds dfs_state" "reach.invar_1 dfs_state" "invar_t_pos dfs_state"
  shows "invar_t_pos (reach.DFS_skel_upd1 dfs_state)"
proof(rule invar_t_pos_intro)
  let ?sel = "sel (\<N>\<^sub>G (hd (stack dfs_state)) -\<^sub>G seen dfs_state)"
  have stk: "stack (reach.DFS_skel_upd1 dfs_state) = ?sel # stack dfs_state"
    by (simp add: reach.DFS_skel_upd1_def Let_def)
  have sen: "seen (reach.DFS_skel_upd1 dfs_state) = insert ?sel (seen dfs_state)"
    by (simp add: reach.DFS_skel_upd1_def Let_def)
  have vinv: "vset_inv (seen dfs_state)"
    using assms(2)
    by (auto simp: reach.invar_1_def elim!: invar_props_elims)
  show "t \<notin> t_set (seen (reach.DFS_skel_upd1 dfs_state)) \<or> t \<in> set (stack (reach.DFS_skel_upd1 dfs_state))"
  proof(cases "t = ?sel")
    case True
    thus ?thesis
      using stk
      by auto
  next
    case False
    have disj: "t \<notin> t_set (seen dfs_state) \<or> t \<in> set (stack dfs_state)"
      using assms(3)[unfolded invar_t_pos_def] .
    show ?thesis
    proof(cases "t \<in> set (stack dfs_state)")
      case True
      with stk show ?thesis
        by auto
    next
      case no_stk: False
      with disj have t_not_seen: "t \<notin> t_set (seen dfs_state)"
        by blast
      with False sen vinv show ?thesis
        by (auto simp: Graph.vset.set.set_insert)
    qed
  qed
qed

lemma invar_t_pos_holds_2[invar_holds_intros]:
  "\<lbrakk>reach.DFS_skel_call_2_conds dfs_state; invar_t_pos dfs_state\<rbrakk>
     \<Longrightarrow> invar_t_pos (reach.DFS_skel_upd2 dfs_state)"
proof(rule invar_t_pos_intro, elim invar_t_pos_props call_cond_elims exE, goal_cases)
  case (1 v stack_tl)
  have hd_ne: "hd (stack dfs_state) \<noteq> t"
    using 1
    by (auto simp: found_unfold)
  show ?case
    using 1 hd_ne
    by (auto simp: upd2_unfold)
qed

lemma invar_t_pos_holds_4[invar_holds_intros]:
  "\<lbrakk>reach.DFS_skel_ret_1_conds dfs_state; invar_t_pos dfs_state\<rbrakk>
     \<Longrightarrow> invar_t_pos (reach.DFS_skel_ret1 dfs_state)"
  by (auto simp: invar_t_pos_def ret1_unfold)

lemma invar_t_pos_holds_5[invar_holds_intros]:
  "\<lbrakk>reach.DFS_skel_ret_2_conds dfs_state; invar_t_pos dfs_state\<rbrakk>
     \<Longrightarrow> invar_t_pos (reach.DFS_skel_ret2 dfs_state)"
  by (auto simp: invar_t_pos_def ret2_unfold)

lemma invar_t_pos_holds[invar_holds_intros]:
  assumes "reach.DFS_skel_dom dfs_state" "reach.invar_1 dfs_state" "invar_t_pos dfs_state"
  shows "invar_t_pos (reach.DFS_skel dfs_state)"
  using assms(2-)
proof(induction rule: reach.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule reach.DFS_skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-) invar_holds_intros simp: reach.DFS_skel_simps[OF IH(1)])
qed

lemma invar_visited_through_seen_of_general:
  assumes gen:  "reach.invar_visited_through_seen dfs_state"
      and tpos: "invar_t_pos dfs_state"
  shows "invar_visited_through_seen dfs_state"
proof(rule invar_visited_through_seen_intro, goal_cases)
  case (1 v p)
  note v = 1(1) and wb = 1(2) and dp = 1(3)
  have t_dVs: "t \<in> dVs (Graph.digraph_abs G)"
    using wb
    by (auto simp: vwalk_bet_def dest: last_in_set)
  show ?case
  proof(cases "t \<in> t_set (seen dfs_state)")
    case True
    hence "t \<in> set (stack dfs_state)"
      using tpos
      by (auto simp: invar_t_pos_def)
    moreover have "t \<in> set p"
      using wb
      by (auto simp: vwalk_bet_def dest: last_in_set)
    ultimately show ?thesis
      by blast
  next
    case False
    with t_dVs have t_unseen: "t \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_state)"
      by blast
    show ?thesis
      using gen v wb dp t_unseen
      unfolding reach.invar_visited_through_seen_def by blast
  qed
qed

lemma invar_visited_through_seen_holds[invar_holds_intros]:
  assumes "reach.DFS_skel_dom dfs_state" "reach.invar_1 dfs_state" "reach.invar_seen_stack dfs_state"
          "reach.invar_visited_through_seen dfs_state" "invar_t_pos dfs_state"
  shows "invar_visited_through_seen (reach.DFS_skel dfs_state)"
  by (rule invar_visited_through_seen_of_general
        [OF reach.invar_visited_through_seen_holds[OF assms(1-4)]
            invar_t_pos_holds[OF assms(1) assms(2) assms(5)]])

subsection \<open>state relation: seen is monotone\<close>

lemma state_rel_1_props[elim!]: "state_rel_1 dfs_state_1 dfs_state_2 \<Longrightarrow>
                                  (t_set (seen dfs_state_1) \<subseteq> t_set (seen dfs_state_2) \<Longrightarrow> P) \<Longrightarrow> P "
  by (auto simp: state_rel_1_def)

lemma state_rel_1_intro[state_rel_intros]:
  "\<lbrakk>t_set (seen dfs_state_1) \<subseteq> t_set (seen dfs_state_2)\<rbrakk> \<Longrightarrow> state_rel_1 dfs_state_1 dfs_state_2"
  by (auto simp: state_rel_1_def)

lemma state_rel_1_trans:
  "\<lbrakk>state_rel_1 dfs_state_1 dfs_state_2; state_rel_1 dfs_state_2 dfs_state_3\<rbrakk> \<Longrightarrow>
   state_rel_1 dfs_state_1 dfs_state_3"
  by (auto intro!: state_rel_intros)

lemma state_rel_1_holds_1[state_rel_holds_intros]:
  "\<lbrakk>reach.DFS_skel_call_1_conds dfs_state; reach.invar_1 dfs_state\<rbrakk> \<Longrightarrow> state_rel_1 dfs_state (reach.DFS_skel_upd1 dfs_state)"
  by (auto simp: Let_def reach.DFS_skel_upd1_def elim!: invar_props_elims intro!: state_rel_intros)

lemma state_rel_1_holds_2[state_rel_holds_intros]:
  "\<lbrakk>reach.DFS_skel_call_2_conds dfs_state; reach.invar_1 dfs_state\<rbrakk> \<Longrightarrow> state_rel_1 dfs_state (reach.DFS_skel_upd2 dfs_state)"
  by (auto simp: upd2_unfold intro!: state_rel_intros elim: call_cond_elims)

lemma state_rel_1_holds_4[state_rel_holds_intros]:
  "\<lbrakk>reach.DFS_skel_ret_1_conds dfs_state\<rbrakk> \<Longrightarrow> state_rel_1 dfs_state (reach.DFS_skel_ret1 dfs_state)"
  by (auto intro!: state_rel_intros simp: ret1_unfold)

lemma state_rel_1_holds_5[state_rel_holds_intros]:
  "\<lbrakk>reach.DFS_skel_ret_2_conds dfs_state\<rbrakk> \<Longrightarrow> state_rel_1 dfs_state (reach.DFS_skel_ret2 dfs_state)"
  by (auto intro!: state_rel_intros simp: ret2_unfold)

lemma state_rel_1_holds[state_rel_holds_intros]:
   assumes "reach.DFS_skel_dom dfs_state" "reach.invar_1 dfs_state"
   shows "state_rel_1 dfs_state (reach.DFS_skel dfs_state)"
   using assms(2-)
proof(induction rule: reach.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule reach.DFS_skel_cases[where dfs_state = dfs_state])
    by (auto intro: state_rel_1_trans invar_holds_intros state_rel_holds_intros intro!: IH(2-) simp: reach.DFS_skel_simps[OF IH(1)])
qed

subsection \<open>Return-condition tracking\<close>

lemma ret_1[ret_holds_intros]: "reach.DFS_skel_ret_1_conds (dfs_state) \<Longrightarrow> reach.DFS_skel_ret_1_conds (reach.DFS_skel_ret1 dfs_state)"
  by (auto elim!: call_cond_elims intro!: call_cond_intros simp: ret1_unfold)

lemma ret1_holds[ret_holds_intros]:
   assumes "reach.DFS_skel_dom dfs_state" "return (reach.DFS_skel dfs_state) = NotReachable"
   shows "reach.DFS_skel_ret_1_conds (reach.DFS_skel dfs_state)"
   using assms(2-)
proof(induction rule: reach.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule reach.DFS_skel_cases[where dfs_state = dfs_state])
    using IH(4)
    by (auto intro: ret_holds_intros intro!: IH(2-) simp: reach.DFS_skel_simps[OF IH(1)] ret2_unfold)
qed

lemma DFS_correct_ret_1:
  "\<lbrakk>invar_visited_through_seen dfs_state; reach.DFS_skel_ret_1_conds dfs_state; u \<in> t_set (seen dfs_state)\<rbrakk>
         \<Longrightarrow> \<nexists>p. distinct p \<and> vwalk_bet (Graph.digraph_abs G) u p t"
  by (auto elim!: call_cond_elims invar_props_elims)

lemma ret_2[ret_holds_intros]: "reach.DFS_skel_ret_2_conds (dfs_state) \<Longrightarrow> reach.DFS_skel_ret_2_conds (reach.DFS_skel_ret2 dfs_state)"
  by (auto elim!: call_cond_elims intro!: call_cond_intros simp: ret2_unfold reach_found_def)

lemma ret2_holds[ret_holds_intros]:
   assumes "reach.DFS_skel_dom dfs_state" "return (reach.DFS_skel dfs_state) = Reachable"
   shows "reach.DFS_skel_ret_2_conds (reach.DFS_skel dfs_state)"
   using assms(2-)
proof(induction rule: reach.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule reach.DFS_skel_cases[where dfs_state = dfs_state])
    using IH(4)
    by (auto intro: ret_holds_intros intro!: IH(2-) simp: reach.DFS_skel_simps[OF IH(1)] ret1_unfold)
qed

lemma DFS_correct_ret_2:
  "\<lbrakk>invar_2 dfs_state; reach.DFS_skel_ret_2_conds dfs_state\<rbrakk>
         \<Longrightarrow> vwalk_bet (Graph.digraph_abs G) (last (stack dfs_state)) (rev (stack dfs_state)) t"
  by (auto elim!: call_cond_elims invar_props_elims simp: hd_rev vwalk_bet_def reach_found_def
           split: list.splits)

subsection \<open>Initial state invariants\<close>

lemma initial_state_props[invar_holds_intros]:
  "invar_2 initial_state" "invar_s_in_stack initial_state"
  using DFS_axioms
  by (auto simp: initial_state_def reach.invar_2_def reach.invar_s_in_stack_def
                 DFS_axioms_def
           intro!: invar_props_intros)

lemma invar_visited_through_seen_general_initial[invar_holds_intros]:
  "reach.invar_visited_through_seen initial_state"
  by (auto simp: reach.invar_visited_through_seen_def initial_state_def vwalk_bet_def)

lemma invar_t_pos_initial[simp, intro, invar_holds_intros]:
  "invar_t_pos initial_state"
  by (auto simp: invar_t_pos_def initial_state_def)

lemma invar_visited_through_seen_initial[invar_holds_intros]:
  "invar_visited_through_seen (reach.DFS_skel initial_state)"
  by (rule invar_visited_through_seen_holds
        [OF initial_dom initial_invars(1) initial_invars(2)
            invar_visited_through_seen_general_initial invar_t_pos_initial])

subsection \<open>Headline correctness theorems\<close>

lemma DFS_correct_1:
  assumes "return (DFS_reach initial_state) = NotReachable"
  shows   "\<nexists>p. distinct p \<and> vwalk_bet (Graph.digraph_abs G) s p t"
proof-
  have "s \<in> t_set (seen (DFS_reach initial_state))"
    using state_rel_1_holds[OF initial_dom initial_invars(1)]
    by (auto simp: initial_state_def state_rel_1_def)
  thus ?thesis
    using assms
    by(intro DFS_correct_ret_1[where dfs_state = "DFS_reach initial_state"])
      (auto intro!: invar_holds_intros ret_holds_intros initial_dom initial_invars initial_state_props)
qed

lemma DFS_correct_1_strong:
  assumes "return (DFS_reach initial_state) = NotReachable"
  shows   "\<nexists>p. vwalk_bet (Graph.digraph_abs G) s p t"
  using DFS_correct_1[OF assms] vwalk_bet_to_distinct_is_distinct_vwalk_bet
  by(force simp add: distinct_vwalk_bet_def)

lemma DFS_correct_2:
  assumes  "return (DFS_reach initial_state) = Reachable"
  shows "vwalk_bet (Graph.digraph_abs G) s (rev (stack (DFS_reach initial_state))) t" (is ?thesis1)
        "distinct (rev (stack (DFS_reach initial_state)))" (is ?thesis2)
proof-
  have "vwalk_bet
              (Graph.digraph_abs G)
              (last (stack (DFS_reach initial_state)))
              (rev (stack (DFS_reach initial_state))) t"
    using assms
    by(auto intro!: invar_holds_intros ret_holds_intros initial_dom initial_invars initial_state_props
                       DFS_correct_ret_2[where dfs_state = "DFS_reach initial_state"])
  moreover hence "(last (stack (DFS_reach initial_state))) = s"
    by(fastforce intro!: invar_holds_intros initial_dom initial_invars initial_state_props
                 intro: reach.invar_s_in_stack_props[where dfs_state = "DFS_reach initial_state"])+
  ultimately show ?thesis1
    by auto
  show ?thesis2
    using initial_dom initial_invars reach.invar_seen_stack_holds reach.invar_seen_stack_props
    by auto
qed

lemma DFS_correct_2_ex:
  assumes  "return (DFS_reach initial_state) = Reachable"
  shows "\<exists>p. vwalk_bet (Graph.digraph_abs G) s p t"
  using DFS_correct_2(1)[OF assms]
  by blast

subsection \<open>Executable bridge at the initial state\<close>

lemma DFS_impl_to_DFS:
  "DFS_reach_impl initial_state = DFS_reach initial_state"
  using reach.DFS_skel_impl_same[OF initial_dom] .

end

end

text \<open>Degenerate cases: when the source is not a vertex of the graph the run terminates immediately,
returning NotReachable unless the source coincides with the target.\<close>

locale DFS_immediate_termination =
  DFS +
  assumes graph_invar_G: "Graph.graph_inv G"
begin

lemma s_not_in_dVs_not_reachable:
  "\<lbrakk>s \<notin> dVs (Graph.digraph_abs G); s \<noteq> t\<rbrakk> \<Longrightarrow> return (DFS_reach initial_state) = NotReachable"
proof(subst initial_state_def, subst reach.DFS_skel.psimps, goal_cases)
  case 1
  show ?case
    apply(rule reach.DFS_skel.domintros)
    using 1 Graph.s_non_in_dVs_neighb_empty Graph.vset.set.invar_empty Graph.vset.set.invar_insert
          subtract_from_empty
    by (auto intro: reach.DFS_skel.domintros
             simp: reach_found_def reach_on_backtrack_def)
next
  case 2
  have "return (DFS_reach \<lparr>stack = [], seen = insert s \<emptyset>\<^sub>N, return = NotReachable\<rparr>) = NotReachable"
    by(subst reach.DFS_skel.psimps[OF reach.DFS_skel.domintros]) (auto simp: reach_on_empty_def)
  thus ?case
    by (auto simp add: Let_def "2"(2,1) Graph.vset.set.invar_empty Graph.vset.set.invar_insert
                       Graph.s_non_in_dVs_neighb_empty subtract_from_empty
                       reach_found_def reach_on_backtrack_def)
qed

lemma s_not_in_dVs_but_same_as_t_reachable:
  "\<lbrakk>s \<notin> dVs (Graph.digraph_abs G); s = t\<rbrakk> \<Longrightarrow> return (DFS_reach initial_state) = Reachable"
proof(subst initial_state_def, subst reach.DFS_skel.psimps, goal_cases)
  case 1
  show ?case
    apply(rule reach.DFS_skel.domintros)
    using 1
    by (auto simp: reach_found_def)
next
  case 2
  thus ?case
    by (auto simp add: Let_def "2"(2,1) Graph.vset.set.invar_empty Graph.vset.set.invar_insert
                       Graph.s_non_in_dVs_neighb_empty subtract_from_empty
                       reach_found_def reach_on_found_def)
qed

end

end
