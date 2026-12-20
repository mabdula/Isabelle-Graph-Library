theory DFS_Skeleton
  imports Directed_Set_Graphs.Pair_Graph_Specs Data_Structures.Set2_Addons
begin

provenance ai_human

text \<open>A generic DFS skeleton: the search spine (stack/seen) is fixed; per-algorithm semantics
are supplied as the callbacks found/on_found/on_empty/on_backtrack, which may only write the
extensible-record slot 'more.\<close>

record ('ver, 'vset) DFS_skel_state = stack:: "'ver list" seen:: "'vset"

named_theorems call_cond_elims
named_theorems call_cond_intros
named_theorems ret_holds_intros
named_theorems invar_props_intros
named_theorems invar_props_elims
named_theorems invar_holds_intros
named_theorems state_rel_intros
named_theorems state_rel_holds_intros

locale DFS_skel =
  Graph: Pair_Graph_Specs where lookup = lookup +
 set_ops: Set2 vset_empty vset_delete _ t_set vset_inv insert
for lookup :: "'adjmap \<Rightarrow> 'v \<Rightarrow> 'vset option" +
fixes G::"'adjmap" and s::"'v"
  and found       :: "('v,'vset,'more) DFS_skel_state_scheme \<Rightarrow> bool"
  and on_found    :: "('v,'vset,'more) DFS_skel_state_scheme \<Rightarrow> ('v,'vset,'more) DFS_skel_state_scheme"
  and on_empty    :: "('v,'vset,'more) DFS_skel_state_scheme \<Rightarrow> ('v,'vset,'more) DFS_skel_state_scheme"
  and on_backtrack:: "'v \<Rightarrow> ('v,'vset,'more) DFS_skel_state_scheme \<Rightarrow> ('v,'vset,'more) DFS_skel_state_scheme"
begin

abbreviation "neighbourhood' \<equiv> Graph.neighbourhood G"
notation "neighbourhood'" ("\<N>\<^sub>G _" 100)

function (domintros) DFS_skel::"('v,'vset,'more) DFS_skel_state_scheme \<Rightarrow> ('v,'vset,'more) DFS_skel_state_scheme" where
  "DFS_skel dfs_state =
     (case (stack dfs_state) of (v # stack_tl) \<Rightarrow>
       (if found dfs_state then on_found dfs_state
        else (if ((\<N>\<^sub>G v) -\<^sub>G (seen dfs_state)) \<noteq> \<emptyset>\<^sub>N then
                let u = (sel ((\<N>\<^sub>G v) -\<^sub>G (seen dfs_state)));
                    stack' = u # (stack dfs_state);
                    seen' = insert u (seen dfs_state)
                in DFS_skel (dfs_state \<lparr>stack := stack', seen := seen'\<rparr>)
              else
                DFS_skel (on_backtrack v (dfs_state \<lparr>stack := stack_tl\<rparr>))))
     | _ \<Rightarrow> on_empty dfs_state)"
  by pat_completeness auto

partial_function (tailrec) DFS_skel_impl::"('v,'vset,'more) DFS_skel_state_scheme \<Rightarrow> ('v,'vset,'more) DFS_skel_state_scheme" where
  "DFS_skel_impl dfs_state =
     (case (stack dfs_state) of (v # stack_tl) \<Rightarrow>
       (if found dfs_state then on_found dfs_state
        else (if ((\<N>\<^sub>G v) -\<^sub>G (seen dfs_state)) \<noteq> \<emptyset>\<^sub>N then
                let u = (sel ((\<N>\<^sub>G v) -\<^sub>G (seen dfs_state)));
                    stack' = u # (stack dfs_state);
                    seen' = insert u (seen dfs_state)
                in DFS_skel_impl (dfs_state \<lparr>stack := stack', seen := seen'\<rparr>)
              else
                DFS_skel_impl (on_backtrack v (dfs_state \<lparr>stack := stack_tl\<rparr>))))
     | _ \<Rightarrow> on_empty dfs_state)"

lemmas [code] = DFS_skel_impl.simps

lemma DFS_skel_impl_same:
  assumes "DFS_skel_dom state"
  shows   "DFS_skel_impl state = DFS_skel state"
  by(induction rule: DFS_skel.pinduct[OF assms])
    (subst DFS_skel.psimps, simp, subst DFS_skel_impl.simps,
     auto split: list.split if_split simp add: Let_def)

definition "DFS_skel_call_1_conds dfs_state =
    (case (stack dfs_state) of (v # stack_tl) \<Rightarrow>
       (if found dfs_state then False
        else (if ((\<N>\<^sub>G v) -\<^sub>G (seen dfs_state)) \<noteq> \<emptyset>\<^sub>N then True else False))
     | _ \<Rightarrow> False)"

lemma DFS_skel_call_1_conds[call_cond_elims]:
  "DFS_skel_call_1_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<exists>v stack_tl. stack dfs_state = v # stack_tl;
    \<not> found dfs_state;
    (\<N>\<^sub>G (hd (stack dfs_state))) -\<^sub>G (seen dfs_state) \<noteq> \<emptyset>\<^sub>N\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by(auto simp: DFS_skel_call_1_conds_def split: list.splits option.splits if_splits)

definition "DFS_skel_upd1 dfs_state = (
    let
      N = (\<N>\<^sub>G (hd (stack dfs_state)));
      u = (sel ((N -\<^sub>G (seen dfs_state))));
      stack' = u # (stack dfs_state);
      seen' = insert u (seen dfs_state)
    in
      dfs_state \<lparr>stack := stack', seen := seen'\<rparr>)"

definition "DFS_skel_call_2_conds dfs_state =
    (case (stack dfs_state) of (v # stack_tl) \<Rightarrow>
       (if found dfs_state then False
        else (if ((\<N>\<^sub>G v) -\<^sub>G (seen dfs_state)) \<noteq> \<emptyset>\<^sub>N then False else True))
     | _ \<Rightarrow> False)"

lemma DFS_skel_call_2_conds[call_cond_elims]:
  "DFS_skel_call_2_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<exists>v stack_tl. stack dfs_state = v # stack_tl;
    \<not> found dfs_state;
    (\<N>\<^sub>G (hd (stack dfs_state))) -\<^sub>G (seen dfs_state) = \<emptyset>\<^sub>N\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by(auto simp: DFS_skel_call_2_conds_def split: list.splits option.splits if_splits)

definition "DFS_skel_upd2 dfs_state =
  on_backtrack (hd (stack dfs_state)) (dfs_state \<lparr>stack := tl (stack dfs_state)\<rparr>)"

definition "DFS_skel_ret_1_conds dfs_state =
    (case (stack dfs_state) of (v # stack_tl) \<Rightarrow> False | _ \<Rightarrow> True)"

lemma DFS_skel_ret_1_conds[call_cond_elims]:
  "DFS_skel_ret_1_conds dfs_state \<Longrightarrow> \<lbrakk>\<lbrakk>stack dfs_state = []\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by(auto simp: DFS_skel_ret_1_conds_def split: list.splits if_splits)

lemma DFS_skel_ret_1_condsI[call_cond_intros]:
  "\<lbrakk>stack dfs_state = []\<rbrakk> \<Longrightarrow> DFS_skel_ret_1_conds dfs_state"
  by(auto simp: DFS_skel_ret_1_conds_def split: list.splits if_splits)

definition "DFS_skel_ret1 dfs_state = on_empty dfs_state"

definition "DFS_skel_ret_2_conds dfs_state =
    (case (stack dfs_state) of (v # stack_tl) \<Rightarrow> (if found dfs_state then True else False) | _ \<Rightarrow> False)"

lemma DFS_skel_ret_2_conds[call_cond_elims]:
  "DFS_skel_ret_2_conds dfs_state \<Longrightarrow>
   \<lbrakk>\<lbrakk>\<exists>v stack_tl. stack dfs_state = v # stack_tl; found dfs_state\<rbrakk> \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by(auto simp: DFS_skel_ret_2_conds_def split: list.splits if_splits)

lemma DFS_skel_ret_2_condsI[call_cond_intros]:
  "\<lbrakk>\<exists>v stack_tl. stack dfs_state = v # stack_tl; found dfs_state\<rbrakk> \<Longrightarrow> DFS_skel_ret_2_conds dfs_state"
  by(auto simp: DFS_skel_ret_2_conds_def split: list.splits if_splits)

definition "DFS_skel_ret2 dfs_state = on_found dfs_state"

lemma DFS_skel_cases:
  assumes "DFS_skel_call_1_conds dfs_state \<Longrightarrow> P"
      "DFS_skel_call_2_conds dfs_state \<Longrightarrow> P"
      "DFS_skel_ret_1_conds dfs_state \<Longrightarrow> P"
      "DFS_skel_ret_2_conds dfs_state \<Longrightarrow> P"
  shows "P"
proof-
  have "DFS_skel_call_1_conds dfs_state \<or> DFS_skel_call_2_conds dfs_state \<or>
        DFS_skel_ret_1_conds dfs_state \<or> DFS_skel_ret_2_conds dfs_state"
    by (auto simp add: DFS_skel_call_1_conds_def DFS_skel_call_2_conds_def
                        DFS_skel_ret_1_conds_def DFS_skel_ret_2_conds_def
           split: list.split_asm option.split_asm if_splits)
  then show ?thesis
    using assms
    by auto
qed

lemma DFS_skel_simps:
  assumes "DFS_skel_dom dfs_state"
  shows "DFS_skel_call_1_conds dfs_state \<Longrightarrow> DFS_skel dfs_state = DFS_skel (DFS_skel_upd1 dfs_state)"
      "DFS_skel_call_2_conds dfs_state \<Longrightarrow> DFS_skel dfs_state = DFS_skel (DFS_skel_upd2 dfs_state)"
      "DFS_skel_ret_1_conds dfs_state \<Longrightarrow> DFS_skel dfs_state = DFS_skel_ret1 dfs_state"
      "DFS_skel_ret_2_conds dfs_state \<Longrightarrow> DFS_skel dfs_state = DFS_skel_ret2 dfs_state"
  by (auto simp add: DFS_skel.psimps[OF assms] Let_def
                       DFS_skel_call_1_conds_def DFS_skel_upd1_def DFS_skel_call_2_conds_def DFS_skel_upd2_def
                       DFS_skel_ret_1_conds_def DFS_skel_ret1_def
                       DFS_skel_ret_2_conds_def DFS_skel_ret2_def
            split: list.splits option.splits if_splits)

lemma DFS_skel_induct:
  assumes "DFS_skel_dom dfs_state"
  assumes "\<And>dfs_state. \<lbrakk>DFS_skel_dom dfs_state;
                        DFS_skel_call_1_conds dfs_state \<Longrightarrow> P (DFS_skel_upd1 dfs_state);
                        DFS_skel_call_2_conds dfs_state \<Longrightarrow> P (DFS_skel_upd2 dfs_state)\<rbrakk> \<Longrightarrow> P dfs_state"
  shows "P dfs_state"
  apply(rule DFS_skel.pinduct[OF assms(1)])
  apply(rule assms(2)[simplified DFS_skel_call_1_conds_def DFS_skel_upd1_def DFS_skel_call_2_conds_def DFS_skel_upd2_def])
  by (auto simp: Let_def split: list.splits option.splits if_splits)

lemma DFS_skel_domintros:
  assumes "DFS_skel_call_1_conds dfs_state \<Longrightarrow> DFS_skel_dom (DFS_skel_upd1 dfs_state)"
  assumes "DFS_skel_call_2_conds dfs_state \<Longrightarrow> DFS_skel_dom (DFS_skel_upd2 dfs_state)"
  shows "DFS_skel_dom dfs_state"
proof(rule DFS_skel.domintros, goal_cases)
  case (1 x21 x22)
  then show ?case
    using assms(1)[simplified DFS_skel_call_1_conds_def DFS_skel_upd1_def]
    by (force simp: Let_def split: list.splits option.splits if_splits)
next
  case (2 x21 x22)
  then show ?case
    using assms(2)[simplified DFS_skel_call_2_conds_def DFS_skel_upd2_def]
    by (force simp: Let_def split: list.splits option.splits if_splits)
qed

definition "DFS_skel_axioms = (Graph.graph_inv G \<and> Graph.finite_graph G \<and> Graph.finite_vsets G)"

definition "invar_1 dfs_state = vset_inv (seen dfs_state)"

definition "invar_seen_stack dfs_state \<longleftrightarrow>
    distinct (stack dfs_state)
    \<and> set (stack dfs_state) \<subseteq> t_set (seen dfs_state)
    \<and> t_set (seen dfs_state) \<subseteq> dVs (Graph.digraph_abs G)"

definition "invar_2 dfs_state = (Vwalk.vwalk (Graph.digraph_abs G) (rev (stack dfs_state)))"

definition "invar_visited_through_seen dfs_state =
  (\<forall>v \<in> t_set (seen dfs_state). (\<forall>w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_state).
     (\<forall>p. Vwalk.vwalk_bet (Graph.digraph_abs G) v p w \<and> distinct p
          \<longrightarrow> (set p \<inter> set (stack dfs_state) \<noteq> {}))))"

definition "invar_s_in_stack dfs_state = (stack dfs_state \<noteq> [] \<longrightarrow> last (stack dfs_state) = s)"

definition "call_1_measure dfs_state = card (dVs (Graph.digraph_abs G) - t_set (seen dfs_state))"

definition "call_2_measure dfs_state = card (set (stack dfs_state))"

definition "DFS_skel_term_rel' = (call_1_measure) <*mlex*> (call_2_measure) <*mlex*> {}"

end

text \<open>The reasoning layer: the callbacks must not disturb the search spine (stack/seen), and the
graph is well-formed. Under these the structural invariants and termination hold generically.\<close>

locale DFS_skel_thms = DFS_skel +
  assumes DFS_skel_axioms: DFS_skel_axioms
    and on_found_stack[simp]:     "stack (on_found st) = stack st"
    and on_found_seen[simp]:      "seen (on_found st) = seen st"
    and on_empty_stack[simp]:     "stack (on_empty st) = stack st"
    and on_empty_seen[simp]:      "seen (on_empty st) = seen st"
    and on_backtrack_stack[simp]: "stack (on_backtrack v st) = stack st"
    and on_backtrack_seen[simp]:  "seen (on_backtrack v st) = seen st"
begin

context
includes set_ops.automation2 and Graph.adjmap.automation and Graph.vset.set.automation
begin

lemma graph_inv[simp,intro]:
          "Graph.graph_inv G"
          "Graph.finite_graph G"
          "Graph.finite_vsets G"
  using DFS_skel_axioms
  by (auto simp: DFS_skel_axioms_def)

lemma finite_neighbourhoods[simp]:
          "lookup G v = Some N \<Longrightarrow> finite (t_set N)"
  using graph_inv(3)
  by fastforce

lemmas simps[simp] = Graph.neighbourhood_abs[OF graph_inv(1)] Graph.are_connected_abs[OF graph_inv(1)]

lemma invar_1_props[invar_props_elims]:
  "invar_1 dfs_state \<Longrightarrow> (\<lbrakk>vset_inv (seen dfs_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_1_def)

lemma invar_1_intro[invar_props_intros]: "\<lbrakk>vset_inv (seen dfs_state)\<rbrakk> \<Longrightarrow> invar_1 dfs_state"
  by (auto simp: invar_1_def)

lemma invar_1_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_1_conds dfs_state; invar_1 dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_skel_upd1 dfs_state)"
  by (auto simp: Let_def DFS_skel_upd1_def elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_1 dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_skel_upd2 dfs_state)"
  by (auto simp: DFS_skel_upd2_def elim!: invar_props_elims intro: invar_props_intros)

lemma invar_1_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_1_conds dfs_state; invar_1 dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_skel_ret1 dfs_state)"
  by (auto elim!: invar_props_elims intro: invar_props_intros simp: DFS_skel_ret1_def)

lemma invar_1_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_2_conds dfs_state; invar_1 dfs_state\<rbrakk> \<Longrightarrow> invar_1 (DFS_skel_ret2 dfs_state)"
  by (auto elim!: invar_props_elims intro: invar_props_intros simp: DFS_skel_ret2_def)

lemma invar_1_holds[invar_holds_intros]:
   assumes "DFS_skel_dom dfs_state" "invar_1 dfs_state"
   shows "invar_1 (DFS_skel dfs_state)"
  using assms(2)
proof(induction rule: DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-4) invar_holds_intros simp: DFS_skel_simps[OF IH(1)])
qed

lemma invar_seen_stack_props[invar_props_elims]:
   "invar_seen_stack dfs_state \<Longrightarrow>
     (\<lbrakk>distinct (stack dfs_state); set (stack dfs_state) \<subseteq> t_set (seen dfs_state);
       t_set (seen dfs_state) \<subseteq> dVs (Graph.digraph_abs G)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P "
  by (auto simp: invar_seen_stack_def)

lemma invar_seen_stack_intro[invar_props_intros]:
  "\<lbrakk>distinct (stack dfs_state); set (stack dfs_state) \<subseteq> t_set (seen dfs_state);
    t_set (seen dfs_state) \<subseteq> dVs (Graph.digraph_abs G)\<rbrakk> \<Longrightarrow> invar_seen_stack dfs_state"
  by (auto simp: invar_seen_stack_def)

lemma invar_seen_stack_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_1_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_stack (DFS_skel_upd1 dfs_state)"
  by (force simp: Let_def DFS_skel_upd1_def elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     invar_seen_stack (DFS_skel_upd2 dfs_state)"
  by (auto elim!: call_cond_elims simp: DFS_skel_upd2_def
           elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_holds_4[invar_holds_intros]:
   "\<lbrakk>DFS_skel_ret_1_conds dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
       invar_seen_stack (DFS_skel_ret1 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros simp: DFS_skel_ret1_def)

lemma invar_seen_stack_holds_5[invar_holds_intros]:
   "\<lbrakk>DFS_skel_ret_2_conds dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
       invar_seen_stack (DFS_skel_ret2 dfs_state)"
  by (auto elim!: invar_props_elims intro!: invar_props_intros simp: DFS_skel_ret2_def)

lemma invar_seen_stack_holds[invar_holds_intros]:
   assumes "DFS_skel_dom dfs_state" "invar_1 dfs_state" "invar_seen_stack dfs_state"
   shows "invar_seen_stack (DFS_skel dfs_state)"
   using assms(2-)
proof(induction rule: DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-5) invar_holds_intros simp: DFS_skel_simps[OF IH(1)])
qed

lemma invar_2_props[invar_props_elims]:
  "invar_2 dfs_state \<Longrightarrow>
   (Vwalk.vwalk (Graph.digraph_abs G) (rev (stack dfs_state)) \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_2_def)

lemma invar_2_intro[invar_props_intros]:
  "Vwalk.vwalk (Graph.digraph_abs G) (rev (stack dfs_state)) \<Longrightarrow> invar_2 dfs_state"
  by (auto simp: invar_2_def)

lemma invar_2_holds_1[invar_holds_intros]:
  assumes "DFS_skel_call_1_conds dfs_state" "invar_1 dfs_state" "invar_2 dfs_state"
  shows "invar_2 (DFS_skel_upd1 dfs_state)"
  using assms graph_inv
  by (force simp: Let_def DFS_skel_upd1_def elim!: call_cond_elims
       elim!: invar_props_elims intro!: Vwalk.vwalk_append2 invar_props_intros)

lemma invar_2_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_2 dfs_state\<rbrakk> \<Longrightarrow> invar_2 (DFS_skel_upd2 dfs_state)"
  by (auto simp: DFS_skel_upd2_def dest!: append_vwalk_pref elim!: invar_props_elims
           intro!: invar_props_intros elim: call_cond_elims)

lemma invar_2_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_1_conds dfs_state; invar_2 dfs_state\<rbrakk> \<Longrightarrow> invar_2 (DFS_skel_ret1 dfs_state)"
  by (auto simp: DFS_skel_ret1_def elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_2_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_2_conds dfs_state; invar_2 dfs_state\<rbrakk> \<Longrightarrow> invar_2 (DFS_skel_ret2 dfs_state)"
  by (auto simp: DFS_skel_ret2_def elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_2_holds[invar_holds_intros]:
  assumes "DFS_skel_dom dfs_state" "invar_1 dfs_state" "invar_2 dfs_state"
  shows "invar_2 (DFS_skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-5) invar_holds_intros simp: DFS_skel_simps[OF IH(1)])
qed

lemma invar_visited_through_seen_props[invar_props_elims]:
   "invar_visited_through_seen dfs_state \<Longrightarrow>
     (\<lbrakk>\<And>v w p. \<lbrakk>v \<in> t_set (seen dfs_state); w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_state);
        Vwalk.vwalk_bet (Graph.digraph_abs G) v p w; distinct p\<rbrakk> \<Longrightarrow>
        set p \<inter> set (stack dfs_state) \<noteq> {}\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  using invar_visited_through_seen_def
  by blast

lemma invar_visited_through_seen_intro[invar_props_intros]:
  "\<lbrakk>\<And>v w p. \<lbrakk>v \<in> t_set (seen dfs_state); w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_state);
              Vwalk.vwalk_bet (Graph.digraph_abs G) v p w; distinct p\<rbrakk> \<Longrightarrow>
              set p \<inter> set (stack dfs_state) \<noteq> {}\<rbrakk> \<Longrightarrow> invar_visited_through_seen dfs_state"
  by (auto simp: invar_visited_through_seen_def)

lemma invar_visited_through_seen_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_1_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
    invar_visited_through_seen dfs_state\<rbrakk>
    \<Longrightarrow> invar_visited_through_seen (DFS_skel_upd1 dfs_state)"
proof(intro invar_props_intros, goal_cases)
  case (1 v w p)
  let ?v = "hd (stack dfs_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_state))"
  have seen_expr: "t_set (seen (DFS_skel_upd1 dfs_state)) = t_set (seen dfs_state) \<union> {?w}"
    using \<open>invar_1 dfs_state\<close>
    by (auto simp add: DFS_skel_upd1_def Let_def elim!: invar_props_elims)
  have stack_expr: "stack (DFS_skel_upd1 dfs_state) = ?w # stack dfs_state"
    by (simp add: DFS_skel_upd1_def Let_def)
  from 1(5) seen_expr consider (a) "v = ?w" | (b) "v \<in> t_set (seen dfs_state)"
    by fastforce
  then show ?case
  proof(cases)
    case a
    have "v \<in> set p"
      using hd_of_vwalk_bet''[OF 1(7)] a
      by simp
    with stack_expr a show ?thesis
      by auto
  next
    case b
    have w_old_unseen: "w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_state)"
      using 1(6) seen_expr
      by auto
    have "set p \<inter> set (stack dfs_state) \<noteq> {}"
      using \<open>invar_visited_through_seen dfs_state\<close> b w_old_unseen 1(7) 1(8)
      unfolding invar_visited_through_seen_def by blast
    then show ?thesis
      by (auto simp add: DFS_skel_upd1_def Let_def)
  qed
qed

lemma invar_visited_through_seen_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state;
    invar_visited_through_seen dfs_state\<rbrakk>
    \<Longrightarrow> invar_visited_through_seen (DFS_skel_upd2 dfs_state)"
proof(rule invar_props_intros, elim invar_visited_through_seen_props call_cond_elims exE, goal_cases)
  case (1 v w p v' stack_tl)
  hence "set p \<inter> set (stack dfs_state) \<noteq> {}"
    by (auto simp: DFS_skel_upd2_def)
  then obtain u where "u \<in> set p \<inter> set (stack dfs_state)"
    by auto
  show ?case
  proof(cases "u \<in> set stack_tl")
    case True
    thus ?thesis
      using 1 \<open>u \<in> set p \<inter> set (stack dfs_state)\<close>
      by (auto simp: DFS_skel_upd2_def)
  next
    case False
    hence "u = v'"
      using 1 \<open>u \<in> set p \<inter> set (stack dfs_state)\<close>
      by auto
    then obtain p1 p2 where [simp]: "p = p1 @ [v'] @ p2"
      using \<open>u \<in> set p \<inter> set (stack dfs_state)\<close>
      by (auto simp: in_set_conv_decomp)
    hence "set (v' # p2) \<inter> set (stack dfs_state) \<noteq> {}"
      using 1
      by (auto simp: DFS_skel_upd2_def)
    show ?thesis
    proof(cases "p2 = []")
      case True
      with \<open>p = p1 @ [v'] @ p2\<close> 1(5) have "v' = w"
        by (simp add: vwalk_bet_snoc)
      with 1(4) have "v' \<notin> t_set (seen (dfs_state))"
        using \<open>invar_1 dfs_state\<close>
        by (auto simp add: DFS_skel_upd2_def elim!: invar_props_elims)
      moreover have "v' \<in> t_set (seen dfs_state)"
        using 1(2) 1(10)
        by (auto elim!: invar_props_elims)
      ultimately show ?thesis
        by blast
    next
      case False
      hence hd_p2_nbr: "hd p2 \<in> t_set (\<N>\<^sub>G v')"
        using \<open>vwalk_bet (Graph.digraph_abs G) v p w\<close>
        by (auto dest!: split_vwalk simp: neq_Nil_conv)
      have "hd p2 \<in> t_set (seen dfs_state)"
      proof-
        have hd_eq: "hd (stack dfs_state) = v'"
          using 1
          by simp
        have "t_set (\<N>\<^sub>G v') - t_set (seen dfs_state) = t_set ((\<N>\<^sub>G v') -\<^sub>G (seen dfs_state))"
          using \<open>invar_1 dfs_state\<close>
          by (auto elim!: invar_1_props)
        moreover have "(\<N>\<^sub>G v') -\<^sub>G (seen dfs_state) = \<emptyset>\<^sub>N"
          using 1 hd_eq
          by simp
        ultimately show "hd p2 \<in> t_set (seen dfs_state)"
          using hd_p2_nbr
          by auto
      qed

      have "v' \<in> t_set (seen dfs_state)"
        using 1(10) \<open>invar_seen_stack dfs_state\<close>
        by (force elim!: invar_props_elims)

      from split_vwalk 1(5) \<open>p = p1 @ [v'] @ p2\<close>
        have "Vwalk.vwalk_bet (Graph.digraph_abs G) v' (v' # p2) w"
          by force
      from 1(6) have "distinct (v' # p2)"
        by simp
      from 1(4)
        have "w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_state)"
        by (auto simp: DFS_skel_upd2_def)

      from 1(7)[OF \<open>v' \<in> t_set (seen dfs_state)\<close> this \<open>Vwalk.vwalk_bet (Graph.digraph_abs G) v' (v' # p2) w\<close>
        \<open>distinct (v' # p2)\<close>]
        have "set (v' # p2) \<inter> set (stack dfs_state) \<noteq> {}"
          by simp
      have "set p2 \<inter> set (stack dfs_state) \<noteq> {}"
      proof-
        have "Vwalk.vwalk_bet (Graph.digraph_abs G) (hd p2) p2 w"
          using \<open>Vwalk.vwalk_bet (Graph.digraph_abs G) v' (v' # p2) w\<close> False
          by (rule vwalk_bet_cons)
        moreover have "distinct p2"
          using \<open>distinct (v' # p2)\<close>
          by simp
        ultimately show ?thesis
          by (rule 1(7)[OF \<open>hd p2 \<in> t_set (seen dfs_state)\<close>
                \<open>w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_state)\<close>])
      qed
      moreover have "v' \<notin> set p2"
        using \<open>distinct p\<close>
        by auto
      ultimately have "set p2 \<inter> set (stack (DFS_skel_upd2 dfs_state)) \<noteq> {}"
        using 1
        by (auto simp: DFS_skel_upd2_def)
      then show ?thesis
        by auto
    qed
  qed
qed

lemma invar_visited_through_seen_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_1_conds dfs_state; invar_visited_through_seen dfs_state\<rbrakk> \<Longrightarrow>
    invar_visited_through_seen (DFS_skel_ret1 dfs_state)"
  by (auto simp: DFS_skel_ret1_def invar_visited_through_seen_def)

lemma invar_visited_through_seen_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_2_conds dfs_state; invar_visited_through_seen dfs_state\<rbrakk> \<Longrightarrow>
    invar_visited_through_seen (DFS_skel_ret2 dfs_state)"
  by (auto simp: DFS_skel_ret2_def invar_visited_through_seen_def)

lemma invar_visited_through_seen_holds[invar_holds_intros]:
  assumes "DFS_skel_dom dfs_state" "invar_1 dfs_state" "invar_seen_stack dfs_state"
          "invar_visited_through_seen dfs_state"
  shows "invar_visited_through_seen (DFS_skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-6) invar_holds_intros simp: DFS_skel_simps[OF IH(1)])
qed

lemma invar_s_in_stack_props[invar_props_elims]:
  "invar_s_in_stack dfs_state \<Longrightarrow>
     (\<lbrakk>(stack dfs_state \<noteq> [] \<Longrightarrow> last (stack dfs_state) = s)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_s_in_stack_def)

lemma invar_s_in_stack_intro[invar_props_intros]:
  "\<lbrakk>(stack dfs_state \<noteq> [] \<Longrightarrow> last (stack dfs_state) = s)\<rbrakk> \<Longrightarrow> invar_s_in_stack dfs_state"
  by (auto simp: invar_s_in_stack_def)

lemma invar_s_in_stack_holds_1[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_1_conds dfs_state; invar_1 dfs_state; invar_s_in_stack dfs_state\<rbrakk> \<Longrightarrow>
   invar_s_in_stack (DFS_skel_upd1 dfs_state)"
  by (force simp: Let_def DFS_skel_upd1_def elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_s_in_stack_holds_2[invar_holds_intros]:
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_1 dfs_state; invar_s_in_stack dfs_state\<rbrakk> \<Longrightarrow>
   invar_s_in_stack (DFS_skel_upd2 dfs_state)"
  by (auto simp: DFS_skel_upd2_def elim!: invar_props_elims intro!: invar_props_intros
           elim: call_cond_elims)

lemma invar_s_in_stack_holds_4[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_1_conds dfs_state; invar_s_in_stack dfs_state\<rbrakk> \<Longrightarrow>
   invar_s_in_stack (DFS_skel_ret1 dfs_state)"
  by (auto simp: DFS_skel_ret1_def invar_s_in_stack_def)

lemma invar_s_in_stack_holds_5[invar_holds_intros]:
  "\<lbrakk>DFS_skel_ret_2_conds dfs_state; invar_s_in_stack dfs_state\<rbrakk> \<Longrightarrow>
   invar_s_in_stack (DFS_skel_ret2 dfs_state)"
  by (auto simp: DFS_skel_ret2_def invar_s_in_stack_def)

lemma invar_s_in_stack_holds[invar_holds_intros]:
  assumes "DFS_skel_dom dfs_state" "invar_1 dfs_state" "invar_s_in_stack dfs_state"
  shows "invar_s_in_stack (DFS_skel dfs_state)"
  using assms(2-)
proof(induction rule: DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_state)
  show ?case
    apply(rule DFS_skel_cases[where dfs_state = dfs_state])
    by (auto intro!: IH(2-5) invar_holds_intros simp: DFS_skel_simps[OF IH(1)])
qed

named_theorems termination_intros

lemma in_prod_relI[intro!,termination_intros]:
  "\<lbrakk>f1 a = f1 a'; (a, a') \<in> f2 <*mlex*> r\<rbrakk> \<Longrightarrow> (a,a') \<in> (f1 <*mlex*> f2 <*mlex*> r)"
   by (simp add: mlex_iff)+

definition "less_rel = {(x::nat, y::nat). x < y}"

lemma wf_less_rel[intro!]: "wf less_rel"
  by(auto simp: less_rel_def wf_less)

lemma call_1_measure_nonsym[simp]: "(call_1_measure dfs_state, call_1_measure dfs_state) \<notin> less_rel"
  by (auto simp: less_rel_def)

lemma call_1_terminates[termination_intros]:
  "\<lbrakk>DFS_skel_call_1_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_skel_upd1 dfs_state, dfs_state) \<in> call_1_measure <*mlex*> r"
  by(fastforce elim!: invar_props_elims call_cond_elims
          simp add: DFS_skel_upd1_def call_1_measure_def Let_def
          intro!: mlex_less psubset_card_mono
          dest!: Graph.vset.choose')

lemma call_2_measure_nonsym[simp]: "(call_2_measure dfs_state, call_2_measure dfs_state) \<notin> less_rel"
  by (auto simp: less_rel_def)

lemma call_2_measure_1[termination_intros]:
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_1 dfs_state\<rbrakk> \<Longrightarrow>
    call_1_measure dfs_state = call_1_measure (DFS_skel_upd2 dfs_state)"
  by(auto simp add: DFS_skel_upd2_def call_1_measure_def Let_def)

lemma call_2_terminates[termination_intros]:
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
     (DFS_skel_upd2 dfs_state, dfs_state) \<in> call_2_measure <*mlex*> r"
  by(auto elim!: invar_props_elims call_cond_elims
          simp add: DFS_skel_upd2_def call_2_measure_def
          intro!: mlex_less)

lemma wf_term_rel: "wf DFS_skel_term_rel'"
  by(auto simp: wf_mlex DFS_skel_term_rel'_def)

lemma in_DFS_skel_term_rel'[termination_intros]:
  "\<lbrakk>DFS_skel_call_1_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
            (DFS_skel_upd1 dfs_state, dfs_state) \<in> DFS_skel_term_rel'"
  "\<lbrakk>DFS_skel_call_2_conds dfs_state; invar_1 dfs_state; invar_seen_stack dfs_state\<rbrakk> \<Longrightarrow>
            (DFS_skel_upd2 dfs_state, dfs_state) \<in> DFS_skel_term_rel'"
  by (simp add: DFS_skel_term_rel'_def termination_intros)+

lemma DFS_skel_terminates[termination_intros]:
  assumes "invar_1 dfs_state" "invar_seen_stack dfs_state"
  shows "DFS_skel_dom dfs_state"
  using wf_term_rel assms
proof(induction rule: wf_induct_rule)
  case (less x)
  show ?case
    by (rule DFS_skel_domintros) (auto intro!: invar_holds_intros less in_DFS_skel_term_rel')
qed

end

end
end
