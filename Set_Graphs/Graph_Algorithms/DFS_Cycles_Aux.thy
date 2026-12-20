(*
  Author: Adem Rimpapa
  Author: Mohammad Abdulaziz
*)

theory DFS_Cycles_Aux
  imports DFS_DirCycle
begin

provenance ai_human

text \<open>Undirected-graph cycle detection as an instance of the DFS skeleton. It reuses only the record \<open>('ver,'vset) DFS_dircycle_state\<close>
(skeleton spine plus a finished set and a cycle flag) from \<open>DFS_DirCycle\<close>, not its lemmas. Unlike the
directed instance, the back-edge test excludes the immediate stack parent (\<open>excl\<close>), and the graph is
assumed symmetric and self-loop-free (undirected).\<close>

subsection \<open>Algorithm-independent helper lemmas on the DFS tree edge set\<close>

lemma dfs_tree_aux1:
  assumes "l = v # l_tl" "w \<notin> (set l \<union> F)"
    "\<forall>(x, y) \<in> dG. (x \<in> F \<longrightarrow> y \<in> (set l \<union> F)) \<and> (y \<in> F \<longrightarrow> x \<in> (set l \<union> F))"
  shows
    "set (edges_of_vwalk (rev (w # l))) \<union> set (edges_of_vwalk (w # l)) \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> set (w # l) \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set (w # l)} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> F} =
    {(v, w), (w, v)} \<union>
    set (edges_of_vwalk (rev l)) \<union> set (edges_of_vwalk l) \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> F}"
proof-
  have 1: "set (edges_of_vwalk (w # l)) = {(w, v)} \<union> set (edges_of_vwalk l)"
    using assms(1)
    by simp

  have last_revl: "last (rev l) = v"
    using assms(1)
    by (simp add: last_rev)
  have revlne: "rev l \<noteq> []"
    using assms(1)
    by simp
  have "edges_of_vwalk (rev (w # l)) = (edges_of_vwalk (rev l)) @ [(v, w)]"
    using last_revl revlne
    by (simp add: edges_of_vwalk_append_3)
  then have 2: "set (edges_of_vwalk (rev (w # l))) = {(v, w)} \<union> set (edges_of_vwalk (rev l))"
    by simp

  from assms(2) assms(3)
    have 3: "{(x, y). (x, y) \<in> dG \<and> x \<in> set (w # l) \<and> y \<in> F} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l \<and> y \<in> F}" by auto
  from assms(2) assms(3)
    have 4: "{(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set (w # l)} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l}" by auto

  from 1 2 3 4 show ?thesis
    by auto
qed

lemma dfs_tree_aux2_1:
  assumes "l = v # l_tl" "l_tl = []" "(\<forall>(x, y) \<in> dG. x \<noteq> y)"
  shows
    "set (edges_of_vwalk (rev l_tl)) \<union> set (edges_of_vwalk l_tl) \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y \<in> (insert v F)} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> set l_tl} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> (insert v F)} =
    set (edges_of_vwalk (rev l)) \<union> set (edges_of_vwalk l) \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> F}"
proof-
  have 1: "set (edges_of_vwalk l_tl) = set (edges_of_vwalk l)"
    using assms(1) assms(2)
    by simp
  have 2: "set (edges_of_vwalk (rev l_tl)) = set (edges_of_vwalk (rev l))"
    using assms(1) assms(2)
    by simp

  have 3: "{(x, y). (x, y) \<in> dG \<and> x \<in> set l \<and> y \<in> F} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y \<in> (insert v F)} \<union> {(x, y). (x, y) \<in> dG \<and> x = v \<and> y \<in> F}"
    using assms(1) assms(2)
    by simp

  have 4: "{(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> set l_tl} \<union> {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y = v}"
    using assms(1) assms(2)
    by simp

  have 5: "{(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> (insert v F)} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x = v \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y = v}" using assms(3) by auto

  from 1 2 3 4 5 show ?thesis
    by auto
qed

lemma dfs_tree_aux2_2:
  assumes "l = v # l_tl" "l_tl = u # l_tl_tl" "(\<forall>(x, y) \<in> dG. x \<noteq> y)" "{(u, v), (v, u)} \<subseteq> dG"
    "set l_tl \<inter> F = {}" "\<forall>(x, y) \<in> dG. (x = v \<longrightarrow> y \<noteq> u \<longrightarrow> y \<in> F) \<and> (y = v \<longrightarrow> x \<noteq> u \<longrightarrow> x \<in> F)"
  shows
    "set (edges_of_vwalk (rev l_tl)) \<union> set (edges_of_vwalk l_tl) \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y \<in> (insert v F)} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> set l_tl} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> (insert v F)} =
    set (edges_of_vwalk (rev l)) \<union> set (edges_of_vwalk l) \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> F}"
proof-
  have 1: "set (edges_of_vwalk l) = {(v, u)} \<union> set (edges_of_vwalk l_tl)"
    using assms(1) assms(2)
    by simp

  have last_revlt: "last (rev l_tl) = u"
    using assms(2)
    by (simp add: last_rev)
  have revltne: "rev l_tl \<noteq> []"
    using assms(2)
    by simp
  have "edges_of_vwalk (rev l) = (edges_of_vwalk (rev l_tl)) @ [(u, v)]"
    using last_revlt revltne assms(1)
    by (simp add: edges_of_vwalk_append_3)
  then have 2: "set (edges_of_vwalk (rev l)) = {(u, v)} \<union> set (edges_of_vwalk (rev l_tl))"
    by simp

  have "{(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y = v} =
    {(u, v)} \<union> {(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl_tl \<and> y = v}"
    using assms(2) assms(4)
    by auto
  then have "{(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y = v} = {(u, v)}"
    using assms(5) assms(6)
    by blast
  then have 3: "{(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y \<in> (insert v F)} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y \<in> F} \<union> {(u, v)}" by auto
  have 4: "{(x, y). (x, y) \<in> dG \<and> x \<in> set l \<and> y \<in> F} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> set l_tl \<and> y \<in> F} \<union> {(x, y). (x, y) \<in> dG \<and> x = v \<and> y \<in> F}"
    using assms(1)
    by auto

  have "{(x, y). (x, y) \<in> dG \<and> x = v \<and> y \<in> set l_tl} =
    {(v, u)} \<union> {(x, y). (x, y) \<in> dG \<and> x = v \<and> y \<in> set l_tl_tl}"
    using assms(2) assms(4)
    by auto
  then have "{(x, y). (x, y) \<in> dG \<and> x = v \<and> y \<in> set l_tl} = {(v, u)}"
    using assms(2) assms(5) assms(6)
    by auto
  then have 5: "{(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> set l_tl} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l_tl} \<union> {(v, u)}" by fast
  have 6: "{(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> set l_tl} \<union> {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y = v}"
    using assms(1)
    by auto

  have 7: "{(x, y). (x, y) \<in> dG \<and> x \<in> (insert v F) \<and> y \<in> (insert v F)} =
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x = v \<and> y \<in> F} \<union>
    {(x, y). (x, y) \<in> dG \<and> x \<in> F \<and> y = v}" using assms(3) by auto

  from 1 2 3 4 5 6 7 show ?thesis
    by auto
qed


subsection \<open>The locale and the semantics via the skeleton callbacks\<close>

locale DFS_Aux =
  Graph: Pair_Graph_Specs where lookup = lookup +
 set_ops: Set2 vset_empty vset_delete _ t_set vset_inv insert
for lookup :: "'adjmap \<Rightarrow> 'v \<Rightarrow> 'vset option" +
fixes G::"'adjmap" and s::"'v"
begin

abbreviation "neighbourhood' \<equiv> Graph.neighbourhood G"
notation "neighbourhood'" ("\<N>\<^sub>G _" 100)

text \<open>The back-edge test excludes the immediate stack parent \<open>excl\<close> (undirected DFS).\<close>
definition "aux_found (dfs_state::('v,'vset) DFS_dircycle_state) =
   (case stack dfs_state of [] \<Rightarrow> False
    | (v # stack_tl) \<Rightarrow>
       (((\<N>\<^sub>G v) -\<^sub>G (case stack_tl of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
          \<inter>\<^sub>G (seen dfs_state -\<^sub>G finished dfs_state)) \<noteq> \<emptyset>\<^sub>N)"

definition "aux_on_found (dfs_state::('v,'vset) DFS_dircycle_state) = (dfs_state \<lparr>cycle := True\<rparr>)"

definition "aux_on_empty (dfs_state::('v,'vset) DFS_dircycle_state) = dfs_state"

definition "aux_on_backtrack v (dfs_state::('v,'vset) DFS_dircycle_state) = (dfs_state \<lparr>finished := insert v (finished dfs_state)\<rparr>)"

definition "initial_state =
  \<lparr>stack = [s], seen = insert s \<emptyset>\<^sub>N, finished = \<emptyset>\<^sub>N, cycle = False\<rparr>"

text \<open>We assume the graph is symmetric since we will run the algorithm on undirected graphs, and that
it has no self-loops.\<close>
definition "DFS_Aux_axioms = (
  Graph.graph_inv G \<and> Graph.finite_graph G \<and> Graph.finite_vsets G \<and> s \<in> dVs (Graph.digraph_abs G) \<and>
  (\<forall>(x, y) \<in> (Graph.digraph_abs G). (y, x) \<in> Graph.digraph_abs G) \<and>
  (\<forall>x \<in> dVs (Graph.digraph_abs G). (x, x) \<notin> Graph.digraph_abs G))"

sublocale aux: DFS_skel
  where lookup = lookup and G = G and s = s
    and found = aux_found and on_found = aux_on_found
    and on_empty = aux_on_empty and on_backtrack = aux_on_backtrack
  by unfold_locales

abbreviation "DFS_Aux_skel \<equiv> aux.DFS_skel"
abbreviation "DFS_Aux_skel_impl \<equiv> aux.DFS_skel_impl"

end

locale DFS_Aux_thms = DFS_Aux +
  assumes DFS_Aux_axioms: DFS_Aux_axioms
begin

lemma spine_preservation:
  "stack (aux_on_found st) = stack st" "seen (aux_on_found st) = seen st"
  "stack (aux_on_empty st) = stack st" "seen (aux_on_empty st) = seen st"
  "stack (aux_on_backtrack v st) = stack st" "seen (aux_on_backtrack v st) = seen st"
  by (auto simp: aux_on_found_def aux_on_empty_def aux_on_backtrack_def)

sublocale aux: DFS_skel_thms
  where lookup = lookup and G = G and s = s
    and found = aux_found and on_found = aux_on_found
    and on_empty = aux_on_empty and on_backtrack = aux_on_backtrack
  using DFS_Aux_axioms
  by (unfold_locales)
     (auto simp: aux.DFS_skel_axioms_def DFS_Aux_axioms_def
                 aux_on_found_def aux_on_empty_def aux_on_backtrack_def)

subsection \<open>The DFS tree and the invariants\<close>

definition "dfs_tree dfs_aux_state =
  set (edges_of_vwalk (rev (stack dfs_aux_state))) \<union> set (edges_of_vwalk (stack dfs_aux_state)) \<union>
  {(x, y). (x, y) \<in> (Graph.digraph_abs G) \<and> x \<in> set (stack dfs_aux_state) \<and> y \<in> t_set (finished dfs_aux_state)} \<union>
  {(x, y). (x, y) \<in> (Graph.digraph_abs G) \<and> x \<in> t_set (finished dfs_aux_state) \<and> y \<in> set (stack dfs_aux_state)} \<union>
  {(x, y). (x, y) \<in> (Graph.digraph_abs G) \<and> x \<in> t_set (finished dfs_aux_state) \<and> y \<in> t_set (finished dfs_aux_state)}"

definition "invar_1 dfs_aux_state = (vset_inv (seen dfs_aux_state) \<and> vset_inv (finished dfs_aux_state))"

abbreviation "invar_2 \<equiv> aux.invar_2"

lemma aux_invar_1_gen[invar_holds_intros]: "invar_1 dfs_state \<Longrightarrow> aux.invar_1 dfs_state"
  by (auto simp: aux.invar_1_def invar_1_def elim!: invar_props_elims)

abbreviation "invar_s_in_stack \<equiv> aux.invar_s_in_stack"

definition "invar_seen_stack_finished dfs_aux_state \<longleftrightarrow>
    distinct (stack dfs_aux_state)
    \<and> set (stack dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state)
    \<and> t_set (finished dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state)
    \<and> t_set (finished dfs_aux_state) = t_set (seen dfs_aux_state) - set (stack dfs_aux_state)
    \<and> t_set (seen dfs_aux_state) \<subseteq> dVs (Graph.digraph_abs G)"

definition "invar_finished_vsets dfs_aux_state =
  (\<forall>v \<in> t_set (finished (dfs_aux_state)). t_set (\<N>\<^sub>G v) \<subseteq> t_set (seen (dfs_aux_state)))"

definition "invar_seen_reachable dfs_aux_state =
  (\<forall>v \<in> t_set (seen dfs_aux_state). \<exists>p. awalk (Graph.digraph_abs G) s p v)"

abbreviation "invar_visited_through_seen \<equiv> aux.invar_visited_through_seen"

lemma aux_invar_seen_stack_gen[invar_holds_intros]:
  "invar_seen_stack_finished dfs_state \<Longrightarrow> aux.invar_seen_stack dfs_state"
  by (auto simp: aux.invar_seen_stack_def invar_seen_stack_finished_def)

definition "invar_dfs_tree_seen_1 dfs_aux_state =
  ((dfs_tree dfs_aux_state) = {} \<longrightarrow> t_set (seen dfs_aux_state) = {s})"

definition "invar_dfs_tree_seen_2 dfs_aux_state =
  ((dfs_tree dfs_aux_state) \<noteq> {} \<longrightarrow> dVs (dfs_tree dfs_aux_state) = t_set (seen dfs_aux_state))"

text \<open>If the cycle attribute is false, there does not exist a cycle in dfs_tree.\<close>
definition "invar_cycle_false dfs_aux_state =
   ( \<not>cycle dfs_aux_state \<longrightarrow> (\<nexists>c. cycle' (dfs_tree dfs_aux_state) c))"

text \<open>If the cycle attribute is true, there exists a cycle in the graph.\<close>
definition "invar_cycle_true dfs_aux_state =
            ( cycle dfs_aux_state \<longrightarrow> (\<exists>c. cycle' (Graph.digraph_abs G) c))"

definition "state_rel_1 dfs_aux_state_1 dfs_aux_state_2
              = ( t_set (seen dfs_aux_state_1) \<subseteq> t_set (seen dfs_aux_state_2))"

context
includes set_ops.automation2 and Graph.adjmap.automation and Graph.vset.set.automation
begin

lemma graph_inv[simp,intro]:
          "Graph.graph_inv G"
          "Graph.finite_graph G"
          "Graph.finite_vsets G"
  using DFS_Aux_axioms
  by (auto simp: DFS_Aux_axioms_def)

lemma s_in_G[simp,intro]: "s \<in> dVs (Graph.digraph_abs G)"
  using DFS_Aux_axioms
  by (auto simp: DFS_Aux_axioms_def)

lemma graph_symmetric[simp]:
  "(x, y) \<in> (Graph.digraph_abs G) \<Longrightarrow> (y, x) \<in> (Graph.digraph_abs G)"
  using DFS_Aux_axioms
  by (auto simp: DFS_Aux_axioms_def)

lemma graph_no_self_loops1[simp]:
  "x \<in> dVs (Graph.digraph_abs G) \<Longrightarrow> (x, x) \<notin> Graph.digraph_abs G"
  using DFS_Aux_axioms
  by (auto simp: DFS_Aux_axioms_def)

lemma graph_no_self_loops2[simp]:
  "(x, y) \<in> (Graph.digraph_abs G) \<Longrightarrow> x \<noteq> y"
  using graph_no_self_loops1
  by blast

text \<open>upd2 explicitly: pop the head and mark it finished.\<close>
lemma upd2_unfold:
  "stack (aux.DFS_skel_upd2 st) = tl (stack st)"
  "seen (aux.DFS_skel_upd2 st) = seen st"
  "finished (aux.DFS_skel_upd2 st) = insert (hd (stack st)) (finished st)"
  "cycle (aux.DFS_skel_upd2 st) = cycle st"
  by (auto simp: aux.DFS_skel_upd2_def aux_on_backtrack_def)

lemma upd1_unfold:
  "stack (aux.DFS_skel_upd1 st) = sel ((\<N>\<^sub>G (hd (stack st))) -\<^sub>G seen st) # stack st"
  "seen (aux.DFS_skel_upd1 st) = insert (sel ((\<N>\<^sub>G (hd (stack st))) -\<^sub>G seen st)) (seen st)"
  "finished (aux.DFS_skel_upd1 st) = finished st"
  "cycle (aux.DFS_skel_upd1 st) = cycle st"
  by (auto simp: aux.DFS_skel_upd1_def Let_def)

text \<open>The \<open>found\<close>-condition of the skeleton, exposed in the parent-excluding form.\<close>
lemma found_unfold:
  "stack st = v # stack_tl \<Longrightarrow>
   aux_found st = (((\<N>\<^sub>G v) -\<^sub>G (case stack_tl of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
          \<inter>\<^sub>G (seen st -\<^sub>G finished st) \<noteq> \<emptyset>\<^sub>N)"
  by (simp add: aux_found_def)

text \<open>Exposing the parent-excluding back-edge facts hidden inside the skeleton conditions. The
skeleton's \<open>found\<close> already contains the \<open>excl\<close> test, so \<open>\<not>found\<close> is exactly the empty-intersection
fact from the original \<open>call_1\<close>/\<open>call_2\<close> elims, and the skeleton \<open>ret_2\<close> (found) is the original
\<open>ret_1\<close> (back-edge found).\<close>
lemma call_1_excl:
  assumes "aux.DFS_skel_call_1_conds dfs_aux_state"
  shows "\<exists>v stack_tl. stack dfs_aux_state = v # stack_tl"
    "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) = \<emptyset>\<^sub>N"
    "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (seen dfs_aux_state)) \<noteq> \<emptyset>\<^sub>N"
proof-
  from assms obtain v stack_tl where stk: "stack dfs_aux_state = v # stack_tl"
    and nf: "\<not> aux_found dfs_aux_state"
    and ns: "(\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (seen dfs_aux_state) \<noteq> \<emptyset>\<^sub>N"
    by (auto elim!: call_cond_elims)
  show "\<exists>v stack_tl. stack dfs_aux_state = v # stack_tl"
    using stk
    by blast
  show "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (seen dfs_aux_state)) \<noteq> \<emptyset>\<^sub>N"
    using ns .
  from nf stk found_unfold[of dfs_aux_state v stack_tl]
    show "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) = \<emptyset>\<^sub>N"
    by simp
qed

lemma call_2_excl:
  assumes "aux.DFS_skel_call_2_conds dfs_aux_state"
  shows "\<exists>v stack_tl. stack dfs_aux_state = v # stack_tl"
    "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) = \<emptyset>\<^sub>N"
    "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (seen dfs_aux_state)) = \<emptyset>\<^sub>N"
proof-
  from assms obtain v stack_tl where stk: "stack dfs_aux_state = v # stack_tl"
    and nf: "\<not> aux_found dfs_aux_state"
    and ns: "(\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (seen dfs_aux_state) = \<emptyset>\<^sub>N"
    by (auto elim!: call_cond_elims)
  show "\<exists>v stack_tl. stack dfs_aux_state = v # stack_tl"
    using stk
    by blast
  show "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (seen dfs_aux_state)) = \<emptyset>\<^sub>N"
    using ns .
  from nf stk found_unfold[of dfs_aux_state v stack_tl]
    show "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) = \<emptyset>\<^sub>N"
    by simp
qed

text \<open>The skeleton \<open>ret_2\<close> is the original \<open>ret_1\<close> (back edge found).\<close>
lemma ret_2_found:
  assumes "aux.DFS_skel_ret_2_conds dfs_aux_state"
  shows "\<exists>v stack_tl. stack dfs_aux_state = v # stack_tl"
    "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) \<noteq> \<emptyset>\<^sub>N"
proof-
  from assms obtain v stack_tl where stk: "stack dfs_aux_state = v # stack_tl"
    and f: "aux_found dfs_aux_state"
    by (auto elim!: call_cond_elims)
  show "\<exists>v stack_tl. stack dfs_aux_state = v # stack_tl"
    using stk
    by blast
  from f stk found_unfold[of dfs_aux_state v stack_tl]
    show "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) \<noteq> \<emptyset>\<^sub>N"
    by simp
qed

subsection \<open>invar_1: seen and finished are valid vsets\<close>

lemma invar_1_props[invar_props_elims]:
  "invar_1 dfs_aux_state \<Longrightarrow>
     (\<lbrakk>vset_inv (seen dfs_aux_state); vset_inv (finished dfs_aux_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_1_def)

lemma invar_1_intro[invar_props_intros]:
  "\<lbrakk>vset_inv (seen dfs_aux_state); vset_inv (finished dfs_aux_state)\<rbrakk> \<Longrightarrow> invar_1 dfs_aux_state"
  by (auto simp: invar_1_def)

lemma invar_1_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow> invar_1 (aux.DFS_skel_upd1 dfs_aux_state)"
  by (auto simp: upd1_unfold elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow> invar_1 (aux.DFS_skel_upd2 dfs_aux_state)"
  by (auto simp: upd2_unfold elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow> invar_1 (aux.DFS_skel_ret1 dfs_aux_state)"
  by (auto simp: aux.DFS_skel_ret1_def aux_on_empty_def elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow> invar_1 (aux.DFS_skel_ret2 dfs_aux_state)"
  by (auto simp: aux.DFS_skel_ret2_def aux_on_found_def elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_1_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state"
   shows "invar_1 (aux.DFS_skel dfs_aux_state)"
  using assms(2)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-4) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed

subsection \<open>invar_seen_stack_finished\<close>

lemma invar_seen_stack_finished_props[invar_props_elims]:
  "invar_seen_stack_finished dfs_aux_state \<Longrightarrow>
     (\<lbrakk>distinct (stack dfs_aux_state); set (stack dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state);
      t_set (finished dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state);
      t_set (finished dfs_aux_state) = t_set (seen dfs_aux_state) - set (stack dfs_aux_state);
      t_set (seen dfs_aux_state) \<subseteq> dVs (Graph.digraph_abs G)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_seen_stack_finished_def)

lemma invar_seen_stack_finished_intro[invar_props_intros]:
  "\<lbrakk>distinct (stack dfs_aux_state); set (stack dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state);
      t_set (finished dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state);
      t_set (finished dfs_aux_state) = t_set (seen dfs_aux_state) - set (stack dfs_aux_state);
      t_set (seen dfs_aux_state) \<subseteq> dVs (Graph.digraph_abs G)\<rbrakk> \<Longrightarrow> invar_seen_stack_finished dfs_aux_state"
  by (auto simp: invar_seen_stack_finished_def)

lemma invar_seen_stack_finished_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state; invar_seen_stack_finished dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_seen_stack_finished (aux.DFS_skel_upd1 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  let ?v = "hd (stack dfs_aux_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"
  have "?w \<in> t_set (\<N>\<^sub>G ?v) - t_set (seen dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (auto elim!: invar_props_elims call_cond_elims)
  then have "?w \<notin> set (stack dfs_aux_state)"
    using \<open>invar_seen_stack_finished dfs_aux_state\<close>
    by (auto elim!: invar_props_elims)
  moreover have "(stack (aux.DFS_skel_upd1 dfs_aux_state)) = ?w # stack dfs_aux_state"
    by (auto simp add: upd1_unfold)
  ultimately show ?case
    using \<open>invar_seen_stack_finished dfs_aux_state\<close>
    by (auto simp: upd1_unfold elim!: invar_props_elims)
next
  case 2
  then show ?case
    by (auto simp: upd1_unfold elim!: call_cond_elims elim!: invar_props_elims intro!: invar_props_intros)
next
  case 3
  then show ?case
    by (auto simp: upd1_unfold elim!: call_cond_elims elim!: invar_props_elims intro!: invar_props_intros)
next
  case 4
  let ?v = "hd (stack dfs_aux_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"
  have "set (stack (aux.DFS_skel_upd1 dfs_aux_state)) = {?w} \<union> set (stack dfs_aux_state)"
    by (auto simp add: upd1_unfold)
  moreover have "t_set (seen (aux.DFS_skel_upd1 dfs_aux_state)) = {?w} \<union> t_set (seen dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto simp add: upd1_unfold elim!: invar_props_elims)
  moreover have "?w \<in> t_set (\<N>\<^sub>G ?v) - t_set (seen dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (auto elim!: invar_props_elims call_cond_elims)
  ultimately show ?case
    using \<open>invar_seen_stack_finished dfs_aux_state\<close>
    by (auto simp add: upd1_unfold elim!: invar_props_elims)
next
  case 5
  let ?v = "hd (stack dfs_aux_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"
  have "?w \<in> t_set (\<N>\<^sub>G ?v) - t_set (seen dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (auto elim!: invar_props_elims call_cond_elims)
  then have "?w \<in> dVs (Graph.digraph_abs G)"
    by blast
  moreover have "t_set (seen (aux.DFS_skel_upd1 dfs_aux_state)) = {?w} \<union> t_set (seen dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto simp add: upd1_unfold elim!: invar_props_elims)
  ultimately show ?case
    using \<open>invar_seen_stack_finished dfs_aux_state\<close>
    by (auto simp add: upd1_unfold elim!: invar_props_elims)
qed

lemma invar_seen_stack_finished_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state; invar_seen_stack_finished dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_seen_stack_finished (aux.DFS_skel_upd2 dfs_aux_state)"
  by (force simp: upd2_unfold elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_finished_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_seen_stack_finished dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_seen_stack_finished (aux.DFS_skel_ret1 dfs_aux_state)"
  by (force simp: aux.DFS_skel_ret1_def aux_on_empty_def elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_finished_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_seen_stack_finished dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_seen_stack_finished (aux.DFS_skel_ret2 dfs_aux_state)"
  by (force simp: aux.DFS_skel_ret2_def aux_on_found_def elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_stack_finished_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state" "invar_seen_stack_finished dfs_aux_state"
   shows "invar_seen_stack_finished (aux.DFS_skel dfs_aux_state)"
  using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-5) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed

subsection \<open>invar_finished_vsets: finished vertices have all neighbours seen\<close>

lemma invar_finished_vsets_props[invar_props_elims]:
  "invar_finished_vsets dfs_aux_state \<Longrightarrow>
     (\<lbrakk>\<And>v. v \<in> t_set (finished (dfs_aux_state)) \<Longrightarrow> t_set (\<N>\<^sub>G v) \<subseteq> t_set (seen (dfs_aux_state))\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_finished_vsets_def)

lemma invar_finished_vsets_intro[invar_props_intros]:
  "\<lbrakk>\<And>v. v \<in> t_set (finished (dfs_aux_state)) \<Longrightarrow> t_set (\<N>\<^sub>G v) \<subseteq> t_set (seen (dfs_aux_state))\<rbrakk> \<Longrightarrow>
    invar_finished_vsets dfs_aux_state"
  by (auto simp: invar_finished_vsets_def)

lemma invar_finished_vsets_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state; invar_finished_vsets dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_finished_vsets (aux.DFS_skel_upd1 dfs_aux_state)"
  by (force simp: upd1_unfold elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_finished_vsets_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state; invar_finished_vsets dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_finished_vsets (aux.DFS_skel_upd2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case (1 v)
  let ?v = "hd (stack dfs_aux_state)"
  have finexpr: "t_set (finished (aux.DFS_skel_upd2 dfs_aux_state)) = {?v} \<union> t_set (finished dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto simp add: upd2_unfold elim!: invar_props_elims)
  have vnbrs: "t_set (\<N>\<^sub>G ?v) \<subseteq> t_set (seen (dfs_aux_state))"
  proof-
    have empty: "((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state)) = \<emptyset>\<^sub>N"
      using call_2_excl(3)[OF \<open>aux.DFS_skel_call_2_conds dfs_aux_state\<close>]
      by simp
    have "t_set (\<N>\<^sub>G ?v) - t_set (seen dfs_aux_state) = t_set ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"
      using \<open>invar_1 dfs_aux_state\<close>
      by (auto elim!: invar_props_elims)
    with empty show ?thesis
      by auto
  qed
  have seenexpr: "t_set (seen (aux.DFS_skel_upd2 dfs_aux_state)) = t_set (seen dfs_aux_state)"
    by (auto simp add: upd2_unfold)
  show ?case
    using \<open>invar_finished_vsets dfs_aux_state\<close> \<open>v \<in> t_set (finished (aux.DFS_skel_upd2 dfs_aux_state))\<close>
          finexpr vnbrs seenexpr
    by (force elim!: invar_props_elims)
qed

lemma invar_finished_vsets_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_finished_vsets dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_finished_vsets (aux.DFS_skel_ret1 dfs_aux_state)"
  by (force simp: aux.DFS_skel_ret1_def aux_on_empty_def elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_finished_vsets_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_finished_vsets dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_finished_vsets (aux.DFS_skel_ret2 dfs_aux_state)"
  by (force simp: aux.DFS_skel_ret2_def aux_on_found_def elim!: call_cond_elims
            elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_finished_vsets_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state" "invar_finished_vsets dfs_aux_state"
   shows "invar_finished_vsets (aux.DFS_skel dfs_aux_state)"
  using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-5) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed

subsection \<open>The DFS tree grows correctly: invar_dfs_tree_seen_1 and invar_dfs_tree_seen_2\<close>

text \<open>A shared fact used in the backtrack (upd2) tree-shape proofs: when the stack tail is nonempty,
the second stack entry is a genuine (symmetric) edge, and the current vertex's non-parent neighbours
are all finished. This is derived inside each case from that case's own premises.\<close>

lemma invar_dfs_tree_seen_2_props[invar_props_elims]:
  "invar_dfs_tree_seen_2 dfs_aux_state \<Longrightarrow>
     (\<lbrakk>(dfs_tree dfs_aux_state) \<noteq> {} \<Longrightarrow> dVs (dfs_tree dfs_aux_state) = t_set (seen dfs_aux_state)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_dfs_tree_seen_2_def)

lemma invar_dfs_tree_seen_2_intro[invar_props_intros]:
  "\<lbrakk>(dfs_tree dfs_aux_state) \<noteq> {} \<Longrightarrow> dVs (dfs_tree dfs_aux_state) = t_set (seen dfs_aux_state)\<rbrakk> \<Longrightarrow> invar_dfs_tree_seen_2 dfs_aux_state"
  by (auto simp: invar_dfs_tree_seen_2_def)

lemma invar_dfs_tree_seen_1_props[invar_props_elims]:
  "invar_dfs_tree_seen_1 dfs_aux_state \<Longrightarrow>
     (\<lbrakk>(dfs_tree dfs_aux_state) = {} \<Longrightarrow> t_set (seen dfs_aux_state) = {s}\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_dfs_tree_seen_1_def)

lemma invar_dfs_tree_seen_1_intro[invar_props_intros]:
  "\<lbrakk>(dfs_tree dfs_aux_state) = {} \<Longrightarrow> t_set (seen dfs_aux_state) = {s}\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_1 dfs_aux_state"
  by (auto simp: invar_dfs_tree_seen_1_def)

lemma invar_dfs_tree_seen_1_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state; invar_seen_stack_finished dfs_aux_state;
    invar_finished_vsets dfs_aux_state; invar_dfs_tree_seen_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_1 (aux.DFS_skel_upd1 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  let ?v = "hd (stack dfs_aux_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"

  have stack_expr: "(stack dfs_aux_state) = hd (stack dfs_aux_state) # tl (stack dfs_aux_state)"
    using \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (auto elim!: call_cond_elims)
  have w_not_in_seen: "?w \<notin> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close> \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (force elim!: invar_props_elims call_cond_elims)
  have finished_vsets: "\<forall>(x, y) \<in> (Graph.digraph_abs G).
    (x \<in> t_set (finished dfs_aux_state) \<longrightarrow> y \<in> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state)) \<and>
    (y \<in> t_set (finished dfs_aux_state) \<longrightarrow> x \<in> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state))"
    using \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>invar_finished_vsets dfs_aux_state\<close>
    graph_symmetric Graph.digraph_abs_def
    by (fastforce elim!: invar_props_elims)
  from dfs_tree_aux1[OF stack_expr w_not_in_seen finished_vsets]
    have dfs_tree_expr:
    "dfs_tree (aux.DFS_skel_upd1 dfs_aux_state) =
    {(?v, ?w), (?w, ?v)} \<union> dfs_tree dfs_aux_state"
    unfolding dfs_tree_def by (auto simp add: upd1_unfold)
  with \<open>dfs_tree (aux.DFS_skel_upd1 dfs_aux_state) = {}\<close> show ?case
    by blast
qed

text \<open>Common backtrack-tree computation \<open>dfs_tree (upd2 st) = dfs_tree st\<close>, used by the tree-seen
and cycle-false backtrack proofs. Re-derived from each caller's own premises.\<close>
lemma dfs_tree_upd2_eq:
  assumes "aux.DFS_skel_call_2_conds dfs_aux_state" "invar_1 dfs_aux_state" "invar_2 dfs_aux_state"
    "invar_seen_stack_finished dfs_aux_state"
  shows "dfs_tree (aux.DFS_skel_upd2 dfs_aux_state) = dfs_tree dfs_aux_state"
proof(cases "tl (stack dfs_aux_state)")
  case Nil
  let ?v = "hd (stack dfs_aux_state)"
  have stack_expr: "stack dfs_aux_state = ?v # (tl (stack dfs_aux_state))"
    using \<open>aux.DFS_skel_call_2_conds dfs_aux_state\<close>
    by (force elim!: call_cond_elims)
  from graph_no_self_loops2 have noloop: "\<forall>(x, y) \<in> (Graph.digraph_abs G). x \<noteq> y"
    by blast
  have stack_upd_expr: "stack (aux.DFS_skel_upd2 dfs_aux_state) = tl (stack dfs_aux_state)"
    by (auto simp add: upd2_unfold)
  have finished_upd_expr:
    "t_set (finished (aux.DFS_skel_upd2 dfs_aux_state)) = Set.insert (hd (stack dfs_aux_state)) (t_set (finished dfs_aux_state))"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto simp add: upd2_unfold elim!: invar_props_elims)
  show ?thesis
    unfolding dfs_tree_def stack_upd_expr finished_upd_expr
    using dfs_tree_aux2_1[of "stack dfs_aux_state" "?v" "tl (stack dfs_aux_state)"
      "Graph.digraph_abs G" "t_set (finished dfs_aux_state)", OF stack_expr Nil noloop]
    by blast
next
  case (Cons u l_tl_tl)
  let ?v = "hd (stack dfs_aux_state)"
  have stack_expr: "stack dfs_aux_state = ?v # (tl (stack dfs_aux_state))"
    using \<open>aux.DFS_skel_call_2_conds dfs_aux_state\<close>
    by (force elim!: call_cond_elims)
  from graph_no_self_loops2 have noloop: "\<forall>(x, y) \<in> (Graph.digraph_abs G). x \<noteq> y"
    by blast

  have vw_rev: "Vwalk.vwalk (Graph.digraph_abs G) (rev (stack dfs_aux_state))"
    using \<open>invar_2 dfs_aux_state\<close>
    by (force elim!: invar_props_elims)
  have sym: "\<forall>(x, y) \<in> (Graph.digraph_abs G). (y, x) \<in> (Graph.digraph_abs G)"
    using graph_symmetric
    by auto
  have vw_stack: "Vwalk.vwalk (Graph.digraph_abs G) (stack dfs_aux_state)"
    using vwalk_rev[OF sym vw_rev]
    by simp
  have stk_form: "stack dfs_aux_state = ?v # u # l_tl_tl"
    using stack_expr
    by (simp only: Cons)
  have vw_stack2: "Vwalk.vwalk (Graph.digraph_abs G) (?v # u # l_tl_tl)"
    by (subst stk_form[symmetric], rule vw_stack)
  have "(?v, u) \<in> (Graph.digraph_abs G)"
    by (rule Vwalk.vwalk_cons[OF vw_stack2])
  then have edges_in_G: "{(u, ?v), (?v, u)} \<subseteq> (Graph.digraph_abs G)"
    by auto

  have ssf: "set (stack dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state)"
    "t_set (finished dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state)"
    "t_set (finished dfs_aux_state) = t_set (seen dfs_aux_state) - set (stack dfs_aux_state)"
    using \<open>invar_seen_stack_finished dfs_aux_state\<close> stack_expr
    by (auto elim!: invar_props_elims)
  then have sets_disjoint: "set (tl (stack dfs_aux_state)) \<inter> t_set (finished dfs_aux_state) = {}"
    using Vwalk.list_set_tl
    by fastforce

  have empty_inter: "((\<N>\<^sub>G ?v) -\<^sub>G (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) = \<emptyset>\<^sub>N"
    using call_2_excl(2)[OF \<open>aux.DFS_skel_call_2_conds dfs_aux_state\<close>] .
  have nbr_diff_u: "t_set ((\<N>\<^sub>G ?v) -\<^sub>G (insert u \<emptyset>\<^sub>N)) = t_set (\<N>\<^sub>G ?v) - {u}"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto elim!: invar_props_elims)
  have seen_diff_fin: "t_set (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) = t_set (seen dfs_aux_state) - t_set (finished dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto elim!: invar_props_elims)
  have inter_empty: "t_set ((\<N>\<^sub>G ?v) -\<^sub>G (insert u \<emptyset>\<^sub>N)) \<inter> t_set (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) = {}"
    using empty_inter Cons \<open>invar_1 dfs_aux_state\<close>
    by (fastforce elim!: invar_props_elims)
  then have "(t_set (\<N>\<^sub>G ?v) - {u}) \<inter> (t_set (seen dfs_aux_state) - t_set (finished dfs_aux_state)) = {}"
    using nbr_diff_u seen_diff_fin
    by simp
  moreover have "(t_set (\<N>\<^sub>G ?v) - t_set (seen dfs_aux_state)) = {}"
    using call_2_excl(3)[OF \<open>aux.DFS_skel_call_2_conds dfs_aux_state\<close>] \<open>invar_1 dfs_aux_state\<close>
    by (force elim!: invar_props_elims)
  ultimately have "(t_set (\<N>\<^sub>G ?v) - {u}) \<subseteq> t_set (finished dfs_aux_state)"
    by blast
  with graph_symmetric
    have v_vsets: "\<forall>(x, y) \<in> (Graph.digraph_abs G).
      (x = ?v \<longrightarrow> y \<noteq> u \<longrightarrow> y \<in> t_set (finished dfs_aux_state)) \<and>
      (y = ?v \<longrightarrow> x \<noteq> u \<longrightarrow> x \<in> t_set (finished dfs_aux_state))"
    by blast

  have stack_upd_expr: "stack (aux.DFS_skel_upd2 dfs_aux_state) = tl (stack dfs_aux_state)"
    by (auto simp add: upd2_unfold)
  have finished_upd_expr:
    "t_set (finished (aux.DFS_skel_upd2 dfs_aux_state)) = Set.insert (hd (stack dfs_aux_state)) (t_set (finished dfs_aux_state))"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto simp add: upd2_unfold elim!: invar_props_elims)

  show ?thesis
    unfolding dfs_tree_def stack_upd_expr finished_upd_expr
    using dfs_tree_aux2_2[OF stack_expr Cons noloop edges_in_G sets_disjoint v_vsets]
    by auto
qed

lemma invar_dfs_tree_seen_1_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state; invar_2 dfs_aux_state;
    invar_seen_stack_finished dfs_aux_state;
    invar_dfs_tree_seen_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_1 (aux.DFS_skel_upd2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have dfs_tree_expr: "dfs_tree (aux.DFS_skel_upd2 dfs_aux_state) = dfs_tree dfs_aux_state"
    using dfs_tree_upd2_eq[OF 1(1-4)] .
  have seen_expr: "t_set (seen (aux.DFS_skel_upd2 dfs_aux_state)) = t_set (seen (dfs_aux_state))"
    by (auto simp add: upd2_unfold)
  with dfs_tree_expr \<open>dfs_tree (aux.DFS_skel_upd2 dfs_aux_state) = {}\<close> show ?case
    using \<open>invar_dfs_tree_seen_1 dfs_aux_state\<close>
    by (force elim!: invar_props_elims)
qed

lemma invar_dfs_tree_seen_1_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_dfs_tree_seen_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_1 (aux.DFS_skel_ret1 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have "dfs_tree (aux.DFS_skel_ret1 dfs_aux_state) = dfs_tree dfs_aux_state"
    unfolding dfs_tree_def by (auto simp add: aux.DFS_skel_ret1_def aux_on_empty_def)
  with \<open>dfs_tree (aux.DFS_skel_ret1 dfs_aux_state) = {}\<close> \<open>invar_dfs_tree_seen_1 dfs_aux_state\<close>
    have "t_set (seen dfs_aux_state) = {s}"
    by (force elim!: invar_props_elims)
  then show ?case
    by (auto simp add: aux.DFS_skel_ret1_def aux_on_empty_def)
qed

lemma invar_dfs_tree_seen_1_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_dfs_tree_seen_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_1 (aux.DFS_skel_ret2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have tree_eq: "dfs_tree (aux.DFS_skel_ret2 dfs_aux_state) = dfs_tree dfs_aux_state"
    unfolding dfs_tree_def by (auto simp add: aux.DFS_skel_ret2_def aux_on_found_def)
  with \<open>dfs_tree (aux.DFS_skel_ret2 dfs_aux_state) = {}\<close> \<open>invar_dfs_tree_seen_1 dfs_aux_state\<close>
    have "t_set (seen dfs_aux_state) = {s}"
    by (force elim!: invar_props_elims)
  then show ?case
    by (auto simp add: aux.DFS_skel_ret2_def aux_on_found_def)
qed

lemma invar_dfs_tree_seen_1_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state" "invar_2 dfs_aux_state"
     "invar_seen_stack_finished dfs_aux_state" "invar_finished_vsets dfs_aux_state"
     "invar_dfs_tree_seen_1 dfs_aux_state"
   shows "invar_dfs_tree_seen_1 (aux.DFS_skel dfs_aux_state)"
  using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-8) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed

lemma invar_dfs_tree_seen_2_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state; invar_seen_stack_finished dfs_aux_state;
    invar_finished_vsets dfs_aux_state; invar_dfs_tree_seen_1 dfs_aux_state; invar_dfs_tree_seen_2 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_2 (aux.DFS_skel_upd1 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  let ?v = "hd (stack dfs_aux_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"

  have stack_expr: "(stack dfs_aux_state) = hd (stack dfs_aux_state) # tl (stack dfs_aux_state)"
    using \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (auto elim!: call_cond_elims)
  have w_not_in_seen: "?w \<notin> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close> \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (force elim!: invar_props_elims call_cond_elims)
  have finished_vsets: "\<forall>(x, y) \<in> (Graph.digraph_abs G).
    (x \<in> t_set (finished dfs_aux_state) \<longrightarrow> y \<in> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state)) \<and>
    (y \<in> t_set (finished dfs_aux_state) \<longrightarrow> x \<in> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state))"
    using \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>invar_finished_vsets dfs_aux_state\<close>
    graph_symmetric Graph.digraph_abs_def
    by (fastforce elim!: invar_props_elims)
  from dfs_tree_aux1[OF stack_expr w_not_in_seen finished_vsets]
    have dfs_tree_expr:
    "dfs_tree (aux.DFS_skel_upd1 dfs_aux_state) =
    {(?v, ?w), (?w, ?v)} \<union> dfs_tree dfs_aux_state"
    unfolding dfs_tree_def by (auto simp add: upd1_unfold)

  have seen_expr: "t_set (seen (aux.DFS_skel_upd1 dfs_aux_state)) = t_set (seen (dfs_aux_state)) \<union> {?w}"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto simp add: upd1_unfold elim!: invar_props_elims)

  show ?case
  proof(cases "dfs_tree dfs_aux_state = {}")
    case True
    from True have "edges_of_vwalk (stack dfs_aux_state) = []"
      unfolding dfs_tree_def by blast
    then have stack_single: "(stack dfs_aux_state) = [?v]"
      using \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close> edges_of_vwalk.elims
      by (force elim!: call_cond_elims)
    from True dfs_tree_expr
      have tree_two: "dfs_tree (aux.DFS_skel_upd1 dfs_aux_state) = {(?v, ?w), (?w, ?v)}"
      by simp
    from True have "t_set (seen (dfs_aux_state)) = {s}"
      using \<open>invar_dfs_tree_seen_1 dfs_aux_state\<close>
      by (fastforce elim!: invar_props_elims)
    have s_eq_v: "s = ?v"
    proof-
      have "set (stack dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state)"
        using \<open>invar_seen_stack_finished dfs_aux_state\<close>
        by (auto elim!: invar_props_elims)
      have hd_in: "hd (stack dfs_aux_state) \<in> t_set (seen dfs_aux_state)"
      proof-
        have "hd (stack dfs_aux_state) \<in> set (stack dfs_aux_state)"
          by (subst stack_single, simp)
        with \<open>set (stack dfs_aux_state) \<subseteq> t_set (seen dfs_aux_state)\<close> show ?thesis
          by auto
      qed
      with \<open>t_set (seen (dfs_aux_state)) = {s}\<close> show ?thesis
        by simp
    qed
    then have "t_set (seen (dfs_aux_state)) = {?v}"
      using \<open>t_set (seen (dfs_aux_state)) = {s}\<close>
      by simp
    with seen_expr
      have "t_set (seen (aux.DFS_skel_upd1 dfs_aux_state)) = {?v, ?w}"
        by auto
    with tree_two show ?thesis unfolding dVs_def
      by auto
  next
    case False
    have "?v \<in> dVs (dfs_tree dfs_aux_state)"
      using \<open>invar_seen_stack_finished dfs_aux_state\<close> False \<open>invar_dfs_tree_seen_2 dfs_aux_state\<close>
      \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
      by (force elim!: invar_props_elims call_cond_elims)
    have "?w \<notin> dVs (dfs_tree dfs_aux_state)"
      using \<open>invar_1 dfs_aux_state\<close> \<open>invar_dfs_tree_seen_2 dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
      by (force elim!: invar_props_elims call_cond_elims)
    from \<open>?v \<in> dVs (dfs_tree dfs_aux_state)\<close> \<open>?w \<notin> dVs (dfs_tree dfs_aux_state)\<close>
      have "dVs ({(?v, ?w), (?w, ?v)} \<union> dfs_tree dfs_aux_state) = dVs (dfs_tree dfs_aux_state) \<union> {?w}"
      unfolding dVs_def by blast
    with dfs_tree_expr
      have dVs_expr: "dVs (dfs_tree (aux.DFS_skel_upd1 dfs_aux_state)) = dVs (dfs_tree dfs_aux_state) \<union> {?w}"
      by simp
    from dVs_expr seen_expr False show ?thesis
      using \<open>invar_dfs_tree_seen_2 dfs_aux_state\<close>
      by (auto elim!: invar_props_elims)
  qed
qed

lemma invar_dfs_tree_seen_2_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state; invar_2 dfs_aux_state;
    invar_seen_stack_finished dfs_aux_state; invar_dfs_tree_seen_2 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_2 (aux.DFS_skel_upd2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have dfs_tree_expr: "dfs_tree (aux.DFS_skel_upd2 dfs_aux_state) = dfs_tree dfs_aux_state"
    using dfs_tree_upd2_eq[OF 1(1-4)] .
  have seen_expr: "t_set (seen (aux.DFS_skel_upd2 dfs_aux_state)) = t_set (seen (dfs_aux_state))"
    by (auto simp add: upd2_unfold)
  from \<open>dfs_tree (aux.DFS_skel_upd2 dfs_aux_state) \<noteq> {}\<close> dfs_tree_expr seen_expr
    show ?case
    using \<open>invar_dfs_tree_seen_2 dfs_aux_state\<close>
    by (auto elim!: invar_props_elims)
qed

lemma invar_dfs_tree_seen_2_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_dfs_tree_seen_2 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_2 (aux.DFS_skel_ret1 dfs_aux_state)"
  unfolding invar_dfs_tree_seen_2_def aux.DFS_skel_ret1_def aux_on_empty_def dfs_tree_def by simp

lemma invar_dfs_tree_seen_2_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_dfs_tree_seen_2 dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_dfs_tree_seen_2 (aux.DFS_skel_ret2 dfs_aux_state)"
  unfolding invar_dfs_tree_seen_2_def aux.DFS_skel_ret2_def aux_on_found_def dfs_tree_def by simp

lemma invar_dfs_tree_seen_2_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state" "invar_2 dfs_aux_state"
     "invar_seen_stack_finished dfs_aux_state" "invar_finished_vsets dfs_aux_state"
     "invar_dfs_tree_seen_1 dfs_aux_state" "invar_dfs_tree_seen_2 dfs_aux_state"
   shows "invar_dfs_tree_seen_2 (aux.DFS_skel dfs_aux_state)"
  using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-9) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed


subsection \<open>Cycle-free invariant: invar_cycle_false\<close>

lemma invar_cycle_false_props[invar_props_elims]:
  "invar_cycle_false dfs_aux_state \<Longrightarrow>
     (\<lbrakk>(\<not>cycle dfs_aux_state) \<Longrightarrow> (\<nexists>c. cycle' (dfs_tree dfs_aux_state) c)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_cycle_false_def)

lemma invar_cycle_false_intro[invar_props_intros]:
  "\<lbrakk>(\<not>cycle dfs_aux_state) \<Longrightarrow> (\<nexists>c. cycle' (dfs_tree dfs_aux_state) c)\<rbrakk> \<Longrightarrow> invar_cycle_false dfs_aux_state"
  by (auto simp: invar_cycle_false_def)

lemma invar_cycle_false_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state; invar_seen_stack_finished dfs_aux_state;
    invar_finished_vsets dfs_aux_state; invar_dfs_tree_seen_2 dfs_aux_state; invar_cycle_false dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_cycle_false (aux.DFS_skel_upd1 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  let ?v = "hd (stack dfs_aux_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"

  have vw_neq: "?v \<noteq> ?w"
    using \<open>invar_1 dfs_aux_state\<close> \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (force elim!: invar_props_elims call_cond_elims)
  have stack_expr: "stack dfs_aux_state = hd (stack dfs_aux_state) # tl (stack dfs_aux_state)"
    using \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (auto elim!: call_cond_elims)
  have w_not_in_seen: "?w \<notin> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state)"
    using \<open>invar_1 dfs_aux_state\<close> \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (force elim!: invar_props_elims call_cond_elims)
  have finished_vsets: "\<forall>(x, y) \<in> (Graph.digraph_abs G).
    (x \<in> t_set (finished dfs_aux_state) \<longrightarrow> y \<in> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state)) \<and>
    (y \<in> t_set (finished dfs_aux_state) \<longrightarrow> x \<in> set (stack dfs_aux_state) \<union> t_set (finished dfs_aux_state))"
    using \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>invar_finished_vsets dfs_aux_state\<close>
    graph_symmetric Graph.digraph_abs_def
    by (fastforce elim!: invar_props_elims)
  from dfs_tree_aux1[OF stack_expr w_not_in_seen finished_vsets]
    have dfs_tree_expr:
    "dfs_tree (aux.DFS_skel_upd1 dfs_aux_state) =
    {(?v, ?w), (?w, ?v)} \<union> dfs_tree dfs_aux_state"
    unfolding dfs_tree_def by (auto simp add: upd1_unfold)

  have cycle_eq: "cycle (aux.DFS_skel_upd1 dfs_aux_state) = cycle dfs_aux_state"
    by (auto simp add: upd1_unfold)
  with \<open>\<not>cycle (aux.DFS_skel_upd1 dfs_aux_state)\<close>
    have no_cyc: "\<not>cycle dfs_aux_state"
      by blast

  show ?case
  proof(rule ccontr, goal_cases)
    case 1
    then have "\<exists>c. cycle' (dfs_tree (aux.DFS_skel_upd1 dfs_aux_state)) c"
      by blast
    then obtain c where cyc_upd: "cycle' (dfs_tree (aux.DFS_skel_upd1 dfs_aux_state)) c"
      by blast
    with cycle'_edges_subset have c_sub: "set c \<subseteq> (dfs_tree (aux.DFS_skel_upd1 dfs_aux_state))"
      by blast
    from cycle'_not_subset[OF cyc_upd]
      have "\<not>set c \<subseteq> (dfs_tree dfs_aux_state)"
      using \<open>invar_cycle_false dfs_aux_state\<close> no_cyc
      by (auto elim!: invar_props_elims)
    with dfs_tree_expr c_sub
      have "set c \<inter> {(?v, ?w), (?w, ?v)} \<noteq> {}"
        by blast
    then consider (vw_in) "(?v, ?w) \<in> set c" | (wv_in) "(?w, ?v) \<in> set c"
      by blast
    then show ?case
    proof(cases)
      case vw_in
      from cycle'_adjmap_edge1[OF cyc_upd vw_neq vw_in]
        have "\<exists>z. (?w, z) \<in> set c \<and> z \<noteq> ?v"
          by blast
      then obtain z where wz: "(?w, z) \<in> set c" and "z \<noteq> ?v"
        by blast
      with c_sub dfs_tree_expr
        have "(?w, z) \<in> dfs_tree dfs_aux_state"
          by auto
      then have "?w \<in> t_set (seen dfs_aux_state)"
        using \<open>invar_dfs_tree_seen_2 dfs_aux_state\<close>
        by (auto elim!: invar_props_elims)
      then show ?thesis
        using \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close> \<open>invar_1 dfs_aux_state\<close>
        by (auto elim!: invar_props_elims call_cond_elims)
    next
      case wv_in
      from cycle'_adjmap_edge2[OF cyc_upd vw_neq wv_in]
        have "\<exists>z. (z, ?w) \<in> set c \<and> z \<noteq> ?v"
          by blast
      then obtain z where "(z, ?w) \<in> set c" and "z \<noteq> ?v"
        by blast
      with c_sub dfs_tree_expr
        have "(z, ?w) \<in> dfs_tree dfs_aux_state"
          by auto
      then have "?w \<in> t_set (seen dfs_aux_state)"
        using \<open>invar_dfs_tree_seen_2 dfs_aux_state\<close>
        by (auto elim!: invar_props_elims)
      then show ?thesis
        using \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close> \<open>invar_1 dfs_aux_state\<close>
        by (auto elim!: invar_props_elims call_cond_elims)
    qed
  qed
qed

lemma invar_cycle_false_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state; invar_2 dfs_aux_state;
    invar_seen_stack_finished dfs_aux_state; invar_cycle_false dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_cycle_false (aux.DFS_skel_upd2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have dfs_tree_eq: "dfs_tree (aux.DFS_skel_upd2 dfs_aux_state) = dfs_tree dfs_aux_state"
    using dfs_tree_upd2_eq[OF 1(1-4)] .
  have cycle_eq: "cycle (aux.DFS_skel_upd2 dfs_aux_state) = cycle dfs_aux_state"
    by (auto simp add: upd2_unfold)
  with \<open>\<not>cycle (aux.DFS_skel_upd2 dfs_aux_state)\<close>
    have "\<not>cycle dfs_aux_state"
      by simp
  with dfs_tree_eq \<open>invar_cycle_false dfs_aux_state\<close>
    show ?case
      by (force elim!: invar_props_elims)
qed

lemma invar_cycle_false_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_cycle_false dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_cycle_false (aux.DFS_skel_ret1 dfs_aux_state)"
  unfolding invar_cycle_false_def aux.DFS_skel_ret1_def aux_on_empty_def dfs_tree_def by simp

lemma invar_cycle_false_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_cycle_false dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_cycle_false (aux.DFS_skel_ret2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have "cycle (aux.DFS_skel_ret2 dfs_aux_state) = True"
    by (simp add: aux.DFS_skel_ret2_def aux_on_found_def)
  with \<open>\<not>cycle (aux.DFS_skel_ret2 dfs_aux_state)\<close> show ?case
    by simp
qed

lemma invar_cycle_false_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state" "invar_2 dfs_aux_state"
     "invar_seen_stack_finished dfs_aux_state" "invar_finished_vsets dfs_aux_state"
     "invar_dfs_tree_seen_1 dfs_aux_state" "invar_dfs_tree_seen_2 dfs_aux_state"
     "invar_cycle_false dfs_aux_state"
   shows "invar_cycle_false (aux.DFS_skel dfs_aux_state)"
  using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-10) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed

subsection \<open>Cycle-true invariant: invar_cycle_true\<close>

lemma invar_cycle_true_props[invar_props_elims]:
  "invar_cycle_true dfs_aux_state \<Longrightarrow>
     (\<lbrakk>(cycle dfs_aux_state) \<Longrightarrow> (\<exists>c. cycle' (Graph.digraph_abs G) c)\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_cycle_true_def)

lemma invar_cycle_true_intro[invar_props_intros]:
  "\<lbrakk>(cycle dfs_aux_state) \<Longrightarrow> (\<exists>c. cycle' (Graph.digraph_abs G) c)\<rbrakk> \<Longrightarrow> invar_cycle_true dfs_aux_state"
  by (auto simp: invar_cycle_true_def)

lemma invar_cycle_true_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state;
    invar_cycle_true dfs_aux_state\<rbrakk> \<Longrightarrow> invar_cycle_true (aux.DFS_skel_upd1 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have "cycle (aux.DFS_skel_upd1 dfs_aux_state) = cycle dfs_aux_state"
    by (auto simp add: upd1_unfold)
  with 1 show ?case
    using \<open>invar_cycle_true dfs_aux_state\<close>
    by (auto elim!: invar_props_elims)
qed

lemma invar_cycle_true_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state;
    invar_cycle_true dfs_aux_state\<rbrakk> \<Longrightarrow> invar_cycle_true (aux.DFS_skel_upd2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  have "cycle (aux.DFS_skel_upd2 dfs_aux_state) = cycle dfs_aux_state"
    by (auto simp add: upd2_unfold)
  with 1 show ?case
    using \<open>invar_cycle_true dfs_aux_state\<close>
    by (auto elim!: invar_props_elims)
qed

lemma invar_cycle_true_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_cycle_true dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_cycle_true (aux.DFS_skel_ret1 dfs_aux_state)"
  unfolding invar_cycle_true_def aux.DFS_skel_ret1_def aux_on_empty_def by simp

lemma invar_cycle_true_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_1 dfs_aux_state; invar_2 dfs_aux_state;
    invar_seen_stack_finished dfs_aux_state; invar_cycle_true dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_cycle_true (aux.DFS_skel_ret2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case 1
  \<comment> \<open>cycle (ret2 state) = True, so we need \<exists>c. cycle' G c\<close>
  have cycle_true: "cycle (aux.DFS_skel_ret2 dfs_aux_state) = True"
    by (simp add: aux.DFS_skel_ret2_def aux_on_found_def)
  \<comment> \<open>Back-edge facts from ret_2_found\<close>
  from ret_2_found[OF \<open>aux.DFS_skel_ret_2_conds dfs_aux_state\<close>]
    obtain v stack_tl where stk: "stack dfs_aux_state = v # stack_tl"
      by blast
  from ret_2_found(2)[OF \<open>aux.DFS_skel_ret_2_conds dfs_aux_state\<close>] stk
    have back_edge:
      "((\<N>\<^sub>G (hd (stack dfs_aux_state))) -\<^sub>G
        (case (tl (stack dfs_aux_state)) of [] \<Rightarrow> \<emptyset>\<^sub>N | u # _ \<Rightarrow> insert u \<emptyset>\<^sub>N))
       \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) \<noteq> \<emptyset>\<^sub>N"
    by simp
  let ?v = "hd (stack dfs_aux_state)"
  show ?case
  proof(cases "tl (stack dfs_aux_state)")
    case Nil
    \<comment> \<open>Stack = [v]: The only neighbor in seen-finished would have to be v itself,
        but no self-loops, contradiction.\<close>
    let ?x = "sel (((\<N>\<^sub>G ?v) -\<^sub>G \<emptyset>\<^sub>N) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state))"
    have ne: "((\<N>\<^sub>G ?v) -\<^sub>G \<emptyset>\<^sub>N) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) \<noteq> \<emptyset>\<^sub>N"
      using back_edge Nil
      by simp
    have "\<exists>x. x \<in> t_set (((\<N>\<^sub>G ?v) -\<^sub>G \<emptyset>\<^sub>N) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state))"
      using ne \<open>invar_1 dfs_aux_state\<close>
      by (force elim!: invar_props_elims)
    then obtain x where
      "x \<in> t_set (((\<N>\<^sub>G ?v) -\<^sub>G \<emptyset>\<^sub>N) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state))"
      by blast
    then have "x \<in> t_set (\<N>\<^sub>G ?v)" "x \<in> t_set (seen dfs_aux_state -\<^sub>G finished dfs_aux_state)"
      using \<open>invar_1 dfs_aux_state\<close>
      by (auto elim!: invar_props_elims)
    from graph_no_self_loops1 \<open>x \<in> t_set (\<N>\<^sub>G ?v)\<close>
      have "x \<noteq> ?v"
        by blast
    from \<open>x \<in> t_set (seen dfs_aux_state -\<^sub>G finished dfs_aux_state)\<close>
      have "x \<in> set (stack dfs_aux_state)"
      using \<open>invar_1 dfs_aux_state\<close> \<open>invar_seen_stack_finished dfs_aux_state\<close>
      by (force elim!: invar_props_elims)
    from stk Nil have stack_eq: "stack dfs_aux_state = [?v]"
      by simp
    have "x \<in> set [?v]"
      using \<open>x \<in> set (stack dfs_aux_state)\<close> stack_eq
      by simp
    then have "x = ?v"
      by simp
    with \<open>x \<noteq> ?v\<close> show ?thesis
      by blast
  next
    case (Cons a list)
    let ?x = "sel (((\<N>\<^sub>G ?v) -\<^sub>G (insert a \<emptyset>\<^sub>N)) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state))"
    have ne2: "((\<N>\<^sub>G ?v) -\<^sub>G (insert a \<emptyset>\<^sub>N)) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state) \<noteq> \<emptyset>\<^sub>N"
      using back_edge Cons
      by simp
    have "\<exists>x. x \<in> t_set (((\<N>\<^sub>G ?v) -\<^sub>G (insert a \<emptyset>\<^sub>N)) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state))"
      using ne2 \<open>invar_1 dfs_aux_state\<close>
      by (force elim!: invar_props_elims)
    then obtain x where
      "x \<in> t_set (((\<N>\<^sub>G ?v) -\<^sub>G (insert a \<emptyset>\<^sub>N)) \<inter>\<^sub>G (seen dfs_aux_state -\<^sub>G finished dfs_aux_state))"
      by blast
    then have
      "x \<in> t_set (\<N>\<^sub>G ?v)" "x \<notin> t_set (insert a \<emptyset>\<^sub>N)" "x \<in> t_set (seen dfs_aux_state -\<^sub>G finished dfs_aux_state)"
      using \<open>invar_1 dfs_aux_state\<close>
      by (auto elim!: invar_props_elims)

    from graph_no_self_loops1 \<open>x \<in> t_set (\<N>\<^sub>G ?v)\<close>
      have xv_neq: "x \<noteq> ?v"
        by blast
    from \<open>x \<notin> t_set (insert a \<emptyset>\<^sub>N)\<close> have xa_neq: "x \<noteq> a"
      by simp
    from \<open>x \<in> t_set (seen dfs_aux_state -\<^sub>G finished dfs_aux_state)\<close>
      have x_in_stack: "x \<in> set (stack dfs_aux_state)"
      using \<open>invar_1 dfs_aux_state\<close> \<open>invar_seen_stack_finished dfs_aux_state\<close>
      by (force elim!: invar_props_elims)

    have x_in_rev: "x \<in> set (rev (stack dfs_aux_state))"
      using x_in_stack
      by simp
    then obtain xs zs where xz: "rev (stack dfs_aux_state) = xs @ x # zs"
      using split_list
      by fastforce
    define p_x_v where "p_x_v = x # zs"
    have split: "rev (stack dfs_aux_state) = xs @ p_x_v"
      and p_ne: "p_x_v \<noteq> []"
      and p_hd: "hd p_x_v = x"
      by (simp_all add: p_x_v_def xz)

    have "Vwalk.vwalk (Graph.digraph_abs G) p_x_v"
      using append_vwalk_suff split \<open>invar_2 dfs_aux_state\<close>
      by (force elim!: invar_props_elims)
    moreover have last_p: "last p_x_v = ?v"
    proof-
      have "last (rev (stack dfs_aux_state)) = ?v"
        using stk
        by (simp add: last_rev)
      moreover have "last (rev (stack dfs_aux_state)) = last p_x_v"
        using split p_ne
        by (simp add: last_appendR)
      ultimately show ?thesis
        by simp
    qed
    ultimately have vwb: "Vwalk.vwalk_bet (Graph.digraph_abs G) x p_x_v ?v"
      using p_hd p_ne unfolding vwalk_bet_def
      by blast

    from vwalk_imp_awalk[OF vwb]
      have aw1: "awalk (Graph.digraph_abs G) x (edges_of_vwalk p_x_v) ?v"
      by blast
    have aw2: "awalk (Graph.digraph_abs G) ?v [(?v, x)] x"
      using \<open>x \<in> t_set (\<N>\<^sub>G ?v)\<close>
      unfolding awalk_def dVs_def by auto
    have cycle_awalk: "awalk (Graph.digraph_abs G) x ((edges_of_vwalk p_x_v) @ [(?v, x)]) x"
      using awalk_appendI aw1 aw2
      by simp

    from last_p
      have eov: "(edges_of_vwalk p_x_v) @ [(?v, x)] = edges_of_vwalk (p_x_v @ [x])"
      by (simp add: p_ne edges_of_vwalk_append_3)
    have averts: "awalk_verts x ((edges_of_vwalk p_x_v) @ [(?v, x)]) = p_x_v @ [x]"
    proof-
      have hdpx: "hd (p_x_v @ [x]) = x"
        using p_hd p_ne
        by (simp add: hd_append)
      have "awalk_verts x (edges_of_vwalk (p_x_v @ [x])) = p_x_v @ [x]"
        using awalk_vwalk_id[OF _ hdpx]
        by simp
      then show ?thesis
        using eov
        by simp
    qed
    with p_hd
      have tl_verts: "tl (awalk_verts x ((edges_of_vwalk p_x_v) @ [(?v, x)])) = tl p_x_v @ [x]"
      using p_ne
      by fastforce

    have "distinct (rev (stack dfs_aux_state))"
      using \<open>invar_seen_stack_finished dfs_aux_state\<close>
      by (force elim!: invar_props_elims)
    with split have distinct_p: "distinct p_x_v"
      by force
    have "distinct (tl p_x_v @ [x])"
    proof-
      obtain p' where pcons: "p_x_v = x # p'"
        using p_ne p_hd
        by (cases p_x_v) auto
      have "distinct (x # p')"
        using distinct_p pcons
        by simp
      then have "distinct p'" "x \<notin> set p'"
        by auto
      then have "distinct (p' @ [x])"
        by simp
      then show ?thesis
        using pcons
        by simp
    qed
    with tl_verts
      have distinct_verts: "distinct (tl (awalk_verts x ((edges_of_vwalk p_x_v) @ [(?v, x)])))"
      by simp

    have "length p_x_v \<ge> 2"
    proof-
      have "length p_x_v \<noteq> 0"
        using p_ne
        by simp
      moreover have "length p_x_v \<noteq> 1"
      proof
        assume "length p_x_v = 1"
        then obtain y where "p_x_v = [y]"
          by (cases p_x_v) auto
        then have "hd p_x_v = y" "last p_x_v = y"
          by simp_all
        with p_hd last_p xv_neq show False
          by simp
      qed
      ultimately show ?thesis
        by linarith
    qed

    have "\<exists>ys. stack dfs_aux_state = [hd (stack dfs_aux_state), hd (tl (stack dfs_aux_state))] @ ys"
      using Cons stk
      by (force elim!: call_cond_elims)
    have rev_stk: "\<exists>ys. rev (stack dfs_aux_state) = ys @ [a, ?v]"
    proof-
      from stk Cons have stack_form: "stack dfs_aux_state = ?v # a # list"
        by simp
      have "rev (stack dfs_aux_state) = rev list @ [a, ?v]"
        by (subst stack_form, simp)
      thus ?thesis
        by blast
    qed

    have "\<exists>ys. p_x_v = ys @ [a, ?v]"
    proof-
      from rev_stk obtain ys_0 where rev_eq: "rev (stack dfs_aux_state) = ys_0 @ [a, ?v]"
        by blast
      from split rev_eq have xs_pxv: "xs @ p_x_v = ys_0 @ [a, ?v]"
        by simp
      have bltne: "butlast p_x_v \<noteq> []"
        using \<open>length p_x_v \<ge> 2\<close>
        by (cases p_x_v) auto
      have blt_xs: "xs @ butlast p_x_v = ys_0 @ [a]"
      proof-
        have "butlast (xs @ p_x_v) = xs @ butlast p_x_v"
          using p_ne
          by (simp add: butlast_append)
        moreover have "butlast (ys_0 @ [a, ?v]) = ys_0 @ [a]"
          by (simp add: butlast_append)
        ultimately show ?thesis
          using xs_pxv
          by simp
      qed
      have last_blt: "last (butlast p_x_v) = a"
      proof-
        have "last (xs @ butlast p_x_v) = a"
          using blt_xs
          by simp
        then show ?thesis
          using bltne
          by (simp add: last_appendR)
      qed
      have blt_eq: "butlast p_x_v = butlast (butlast p_x_v) @ [a]"
      proof-
        have "butlast (butlast p_x_v) @ [last (butlast p_x_v)] = butlast p_x_v"
          using bltne
          by (simp add: append_butlast_last_cancel)
        then show ?thesis
          using last_blt
          by simp
      qed
      have "p_x_v = butlast (butlast p_x_v) @ [a, ?v]"
      proof-
        have pxv_blt_inner: "butlast p_x_v @ [last p_x_v] = p_x_v"
          using p_ne
          by (simp add: append_butlast_last_cancel)
        have pxv_blt: "butlast p_x_v @ [?v] = p_x_v"
          using pxv_blt_inner last_p
          by simp
        have "p_x_v = (butlast (butlast p_x_v) @ [a]) @ [?v]"
          using blt_eq pxv_blt
          by simp
        then show ?thesis
          by simp
      qed
      thus ?thesis
        by blast
    qed
    then obtain ys where "p_x_v = ys @ [a, ?v]"
      by blast
    with p_hd xa_neq
      have "ys \<noteq> []"
        by auto
    from \<open>p_x_v = ys @ [a, ?v]\<close> \<open>ys \<noteq> []\<close>
      have "length p_x_v \<ge> 3"
      using Suc_le_eq
      by auto

    with edges_of_vwalk_length_geq_2[OF this]
      have length_greater_2: "length ((edges_of_vwalk p_x_v) @ [(?v, x)]) > 2"
      by auto

    from cycle_awalk distinct_verts length_greater_2
      show ?thesis unfolding cycle'_def Awalk_Defs.cycle_def
        by blast
  qed
qed

lemma invar_cycle_true_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state" "invar_2 dfs_aux_state"
     "invar_seen_stack_finished dfs_aux_state" "invar_cycle_true dfs_aux_state"
   shows "invar_cycle_true (aux.DFS_skel dfs_aux_state)"
  using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-7) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed

subsection \<open>Seen-reachable invariant: invar_seen_reachable\<close>

lemma invar_seen_reachable_props[invar_props_elims]:
  "invar_seen_reachable dfs_aux_state \<Longrightarrow>
     (\<lbrakk>(\<And>v. v \<in> t_set (seen dfs_aux_state) \<Longrightarrow> (\<exists>p. awalk (Graph.digraph_abs G) s p v))\<rbrakk> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: invar_seen_reachable_def)

lemma invar_seen_reachable_intro[invar_props_intros]:
  "\<lbrakk>(\<And>v. v \<in> t_set (seen dfs_aux_state) \<Longrightarrow> (\<exists>p. awalk (Graph.digraph_abs G) s p v))\<rbrakk> \<Longrightarrow>
  invar_seen_reachable dfs_aux_state"
  by (auto simp: invar_seen_reachable_def)

lemma invar_seen_reachable_holds_upd1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state; invar_2 dfs_aux_state;
  invar_s_in_stack dfs_aux_state; invar_seen_stack_finished dfs_aux_state;
  invar_seen_reachable dfs_aux_state\<rbrakk> \<Longrightarrow> invar_seen_reachable (aux.DFS_skel_upd1 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case (1 v)
  let ?v = "hd (stack dfs_aux_state)"
  let ?w = "sel ((\<N>\<^sub>G ?v) -\<^sub>G (seen dfs_aux_state))"

  have seen_expr: "t_set (seen (aux.DFS_skel_upd1 dfs_aux_state)) = t_set (seen (dfs_aux_state)) \<union> {?w}"
    using \<open>invar_1 dfs_aux_state\<close>
    by (auto simp add: upd1_unfold elim!: invar_props_elims)

  have "(?v, ?w) \<in> Graph.digraph_abs G"
    using \<open>invar_1 dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (force elim!: invar_props_elims call_cond_elims)
  then have v_w_awalk:
    "awalk (Graph.digraph_abs G) ?v [(?v, ?w)] ?w"
    by (rule arc_implies_awalk, simp_all)

  have "?v \<in> t_set (seen dfs_aux_state)"
    using \<open>invar_seen_stack_finished dfs_aux_state\<close> \<open>aux.DFS_skel_call_1_conds dfs_aux_state\<close>
    by (fastforce elim: invar_props_elims call_cond_elims)
  then obtain p_v where p_v: "awalk (Graph.digraph_abs G) s p_v ?v"
    using \<open>invar_seen_reachable dfs_aux_state\<close>
    by (force elim: invar_props_elims)
  have w_reachable:
    "\<exists>p_w. awalk (Graph.digraph_abs G) s p_w ?w"
  proof-
    have "awalk (Graph.digraph_abs G) s (p_v @ [(?v, ?w)]) ?w"
      using awalk_appendI[OF p_v v_w_awalk] .
    thus ?thesis
      by blast
  qed

  show ?case
    using seen_expr \<open>invar_seen_reachable dfs_aux_state\<close> w_reachable \<open>v \<in> t_set (seen (aux.DFS_skel_upd1 dfs_aux_state))\<close>
    by (force elim!: invar_props_elims)
qed

lemma invar_seen_reachable_holds_upd2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state; invar_2 dfs_aux_state;
    invar_seen_stack_finished dfs_aux_state; invar_seen_reachable dfs_aux_state\<rbrakk> \<Longrightarrow>
    invar_seen_reachable (aux.DFS_skel_upd2 dfs_aux_state)"
proof(intro invar_props_intros, goal_cases)
  case (1 v)
  have seen_expr: "t_set (seen (aux.DFS_skel_upd2 dfs_aux_state)) = t_set (seen (dfs_aux_state))"
    by (auto simp add: upd2_unfold)
  from seen_expr \<open>v \<in> t_set (seen (aux.DFS_skel_upd2 dfs_aux_state))\<close>
    show ?case
    using \<open>invar_seen_reachable dfs_aux_state\<close>
    by (auto elim!: invar_props_elims)
qed

lemma invar_seen_reachable_holds_ret_1[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_seen_reachable dfs_aux_state\<rbrakk> \<Longrightarrow>
  invar_seen_reachable (aux.DFS_skel_ret1 dfs_aux_state)"
  by (auto simp: aux.DFS_skel_ret1_def aux_on_empty_def elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_reachable_holds_ret_2[invar_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_seen_reachable dfs_aux_state\<rbrakk> \<Longrightarrow>
  invar_seen_reachable (aux.DFS_skel_ret2 dfs_aux_state)"
  by (auto simp: aux.DFS_skel_ret2_def aux_on_found_def elim!: invar_props_elims intro!: invar_props_intros)

lemma invar_seen_reachable_holds[invar_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state" "invar_2 dfs_aux_state"
     "invar_s_in_stack dfs_aux_state" "invar_seen_stack_finished dfs_aux_state"
     "invar_seen_reachable dfs_aux_state"
   shows "invar_seen_reachable (aux.DFS_skel dfs_aux_state)"
  using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro!: IH(2-8) invar_holds_intros simp: aux.DFS_skel_simps[OF IH(1)])
qed

lemma invar_visited_through_seen_holds:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state"
     "invar_seen_stack_finished dfs_aux_state" "invar_visited_through_seen dfs_aux_state"
   shows "invar_visited_through_seen (aux.DFS_skel dfs_aux_state)"
  by (intro aux.invar_visited_through_seen_holds)
     (auto intro: assms aux_invar_1_gen aux_invar_seen_stack_gen)

subsection \<open>State relation and monotonicity\<close>

lemma state_rel_1_props[elim!]:
  "state_rel_1 dfs_aux_state_1 dfs_aux_state_2 \<Longrightarrow>
     (t_set (seen dfs_aux_state_1) \<subseteq> t_set (seen dfs_aux_state_2) \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: state_rel_1_def)

lemma state_rel_1_intro[state_rel_intros]:
  "\<lbrakk>t_set (seen dfs_aux_state_1) \<subseteq> t_set (seen dfs_aux_state_2)\<rbrakk> \<Longrightarrow>
    state_rel_1 dfs_aux_state_1 dfs_aux_state_2"
  by (auto simp: state_rel_1_def)

lemma state_rel_1_trans:
  "\<lbrakk>state_rel_1 dfs_aux_state_1 dfs_aux_state_2; state_rel_1 dfs_aux_state_2 dfs_aux_state_3\<rbrakk> \<Longrightarrow>
   state_rel_1 dfs_aux_state_1 dfs_aux_state_3"
  by (auto intro!: state_rel_intros)

lemma state_rel_1_holds_upd1[state_rel_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_1_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    state_rel_1 dfs_aux_state (aux.DFS_skel_upd1 dfs_aux_state)"
  by (auto simp: upd1_unfold elim!: invar_props_elims intro!: state_rel_intros)

lemma state_rel_1_holds_upd2[state_rel_holds_intros]:
  "\<lbrakk>aux.DFS_skel_call_2_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    state_rel_1 dfs_aux_state (aux.DFS_skel_upd2 dfs_aux_state)"
  by (auto simp: upd2_unfold elim!: invar_props_elims intro!: state_rel_intros)

lemma state_rel_1_holds_ret_1[state_rel_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state\<rbrakk> \<Longrightarrow>
    state_rel_1 dfs_aux_state (aux.DFS_skel_ret1 dfs_aux_state)"
  by (auto intro!: state_rel_intros simp: aux.DFS_skel_ret1_def aux_on_empty_def)

lemma state_rel_1_holds_ret_2[state_rel_holds_intros]:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state\<rbrakk> \<Longrightarrow>
    state_rel_1 dfs_aux_state (aux.DFS_skel_ret2 dfs_aux_state)"
  by (auto intro!: state_rel_intros simp: aux.DFS_skel_ret2_def aux_on_found_def)

lemma state_rel_1_holds[state_rel_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state" "invar_1 dfs_aux_state"
   shows "state_rel_1 dfs_aux_state (aux.DFS_skel dfs_aux_state)"
   using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    by (auto intro: state_rel_1_trans invar_holds_intros state_rel_holds_intros
             intro!: IH(2-) simp: aux.DFS_skel_simps[OF IH(1)])
qed

subsection \<open>Return condition lemmas\<close>

text \<open>In the skeleton, ret_1_conds = stack empty (on_empty path) and ret_2_conds = found (on_found
path). This is the reverse of DFS_Cycles_Aux where ret_1 = found and ret_2 = empty.\<close>

lemma DFS_Aux_ret_1[ret_holds_intros]:
  "aux.DFS_skel_ret_1_conds dfs_aux_state \<Longrightarrow>
    aux.DFS_skel_ret_1_conds (aux.DFS_skel_ret1 dfs_aux_state)"
  by (auto simp: aux.DFS_skel_ret1_def aux_on_empty_def aux_found_def
           elim!: call_cond_elims intro!: call_cond_intros)

lemma DFS_Aux_ret_2[ret_holds_intros]:
  "aux.DFS_skel_ret_2_conds dfs_aux_state \<Longrightarrow>
    aux.DFS_skel_ret_2_conds (aux.DFS_skel_ret2 dfs_aux_state)"
  by (auto simp: aux.DFS_skel_ret2_def aux_on_found_def aux_found_def
           elim!: call_cond_elims intro!: call_cond_intros)

text \<open>Cycle-slot effect of the two returns, stated with the return functions folded so these
      rewrites do not touch the callback parameters inside \<open>aux.DFS_skel\<close> (which would stop
      \<open>aux.DFS_skel_simps\<close> from matching).\<close>
lemma ret_cycle_unfold:
  "cycle (aux.DFS_skel_ret1 st) = cycle st"
  "cycle (aux.DFS_skel_ret2 st) = True"
  by (auto simp: aux.DFS_skel_ret1_def aux.DFS_skel_ret2_def aux_on_empty_def aux_on_found_def)

lemma DFS_Aux_correct_1_ret_2:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; cycle dfs_aux_state;
    invar_cycle_true dfs_aux_state\<rbrakk> \<Longrightarrow>
    (\<exists>c. cycle' (Graph.digraph_abs G) c)"
  by (auto elim!: invar_props_elims)

lemma DFS_Aux_correct_4_ret_2_aux:
  "\<lbrakk>aux.DFS_skel_ret_2_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    vset_inv (seen dfs_aux_state)"
  by (auto elim!: invar_props_elims)

text \<open>When cycle becomes True (was False), the algorithm returned via on_found, so ret_2_conds holds.\<close>
lemma ret1_holds[ret_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state"
       and "cycle (aux.DFS_skel dfs_aux_state) = True"
       and "cycle dfs_aux_state = False"
   shows "aux.DFS_skel_ret_2_conds (aux.DFS_skel dfs_aux_state)"
   using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    using IH(4-5)
    by (auto intro: ret_holds_intros intro!: IH(2-)
             simp: aux.DFS_skel_simps[OF IH(1)] upd1_unfold upd2_unfold ret_cycle_unfold)
qed

text \<open>When cycle stays False, the algorithm returned via on_empty, so ret_1_conds (stack empty) holds.\<close>
lemma ret2_holds[ret_holds_intros]:
   assumes "aux.DFS_skel_dom dfs_aux_state"
       and "cycle (aux.DFS_skel dfs_aux_state) = False"
   shows "aux.DFS_skel_ret_1_conds (aux.DFS_skel dfs_aux_state)"
   using assms(2-)
proof(induction rule: aux.DFS_skel_induct[OF assms(1)])
  case IH: (1 dfs_aux_state)
  show ?case
    apply(rule aux.DFS_skel_cases[where dfs_state = dfs_aux_state])
    using IH(4)
    by (auto intro: ret_holds_intros intro!: IH(2-)
             simp: aux.DFS_skel_simps[OF IH(1)] upd1_unfold upd2_unfold ret_cycle_unfold)
qed

lemma DFS_Aux_correct_2_ret_1:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; \<not>cycle dfs_aux_state;
    invar_seen_stack_finished dfs_aux_state; invar_cycle_false dfs_aux_state\<rbrakk> \<Longrightarrow>
    (\<nexists>c. cycle' ((Graph.digraph_abs G) \<downharpoonright> (t_set (seen dfs_aux_state))) c)"
proof-
  assume "aux.DFS_skel_ret_1_conds dfs_aux_state" "invar_seen_stack_finished dfs_aux_state"
    "\<not>cycle dfs_aux_state" "invar_cycle_false dfs_aux_state"
  then have "\<nexists>c. cycle' (dfs_tree dfs_aux_state) c"
    by (force elim!: invar_props_elims)
  have stack_empty: "stack dfs_aux_state = []"
    using \<open>aux.DFS_skel_ret_1_conds dfs_aux_state\<close>
    by (auto elim!: call_cond_elims)
  then have "dfs_tree dfs_aux_state =
    {(x, y). (x, y) \<in> (Graph.digraph_abs G) \<and>
              x \<in> t_set (finished dfs_aux_state) \<and> y \<in> t_set (finished dfs_aux_state)}"
    unfolding dfs_tree_def by simp
  moreover have "t_set (seen dfs_aux_state) = t_set (finished dfs_aux_state)"
    using stack_empty \<open>invar_seen_stack_finished dfs_aux_state\<close>
    by (force elim!: invar_props_elims)
  ultimately have "dfs_tree dfs_aux_state = ((Graph.digraph_abs G) \<downharpoonright> (t_set (seen dfs_aux_state)))"
    unfolding induce_subgraph_def by blast
  with \<open>\<nexists>c. cycle' (dfs_tree dfs_aux_state) c\<close>
    show "(\<nexists>c. cycle' ((Graph.digraph_abs G) \<downharpoonright> (t_set (seen dfs_aux_state))) c)"
      by auto
qed

lemma DFS_Aux_correct_3_ret_1:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_visited_through_seen dfs_aux_state;
    v \<in> t_set (seen dfs_aux_state);
    w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_aux_state)\<rbrakk> \<Longrightarrow>
      (\<nexists>p. awalk (Graph.digraph_abs G) v p w)"
proof-
  assume "aux.DFS_skel_ret_1_conds dfs_aux_state" "invar_visited_through_seen dfs_aux_state"
    "v \<in> t_set (seen dfs_aux_state)" "w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_aux_state)"
  have vts: "\<forall>p. Vwalk.vwalk_bet (Graph.digraph_abs G) v p w \<and> distinct p \<longrightarrow>
    (set p \<inter> set (stack dfs_aux_state) \<noteq> {})"
    using \<open>invar_visited_through_seen dfs_aux_state\<close>
          \<open>v \<in> t_set (seen dfs_aux_state)\<close> \<open>w \<in> dVs (Graph.digraph_abs G) - t_set (seen dfs_aux_state)\<close>
    by (auto elim: aux.invar_visited_through_seen_props)
  have stk: "stack dfs_aux_state = []"
    using \<open>aux.DFS_skel_ret_1_conds dfs_aux_state\<close>
    by (auto elim!: call_cond_elims)
  then have no_vwalks: "\<nexists>p. distinct p \<and> Vwalk.vwalk_bet (Graph.digraph_abs G) v p w"
    using vts
    by auto
  show "(\<nexists>p. awalk (Graph.digraph_abs G) v p w)"
  proof(rule ccontr, goal_cases)
    case 1
    then obtain p where "awalk (Graph.digraph_abs G) v p w"
      by blast
    from apath_awalk_to_apath[OF this]
      have "apath (Graph.digraph_abs G) v (awalk_to_apath (Graph.digraph_abs G) p) w" .
    with apath_def[of "(Graph.digraph_abs G)" "v"
                      "(awalk_to_apath (Graph.digraph_abs G) p)" "w"]
      have "awalk (Graph.digraph_abs G) v (awalk_to_apath (Graph.digraph_abs G) p) w"
        "distinct (awalk_verts v (awalk_to_apath (Graph.digraph_abs G) p))"
      by auto
    moreover have
      "vwalk_bet (Graph.digraph_abs G) v
        (awalk_verts v (awalk_to_apath (Graph.digraph_abs G) p)) w"
      using awalk_imp_vwalk[OF
        \<open>awalk (Graph.digraph_abs G) v (awalk_to_apath (Graph.digraph_abs G) p) w\<close>]
      by simp
    ultimately show ?case
      using no_vwalks
      by blast
  qed
qed

lemma DFS_Aux_correct_4_ret_1:
  "\<lbrakk>aux.DFS_skel_ret_1_conds dfs_aux_state; invar_1 dfs_aux_state\<rbrakk> \<Longrightarrow>
    vset_inv (seen dfs_aux_state)"
  by (auto elim!: invar_props_elims)

lemma DFS_Aux_correct_5_ret:
  "\<lbrakk>invar_seen_reachable dfs_aux_state; v \<in> t_set (seen dfs_aux_state)\<rbrakk> \<Longrightarrow>
    \<exists>p. awalk (Graph.digraph_abs G) s p v"
  by (auto elim!: invar_props_elims)

subsection \<open>Termination and initial state\<close>

lemma aux_initial_dom: "aux.DFS_skel_dom initial_state"
  by (intro aux.DFS_skel_terminates)
     (auto simp: initial_state_def intro!: invar_props_intros)

lemma initial_state_props:
  "invar_1 initial_state"
  "invar_2 initial_state"
  "invar_seen_stack_finished initial_state"
  "invar_visited_through_seen initial_state"
  "invar_s_in_stack initial_state"
  "invar_finished_vsets initial_state"
  "invar_dfs_tree_seen_1 initial_state"
  "invar_dfs_tree_seen_2 initial_state"
  "invar_cycle_false initial_state"
  "invar_cycle_true initial_state"
  "invar_seen_reachable initial_state"
  "aux.DFS_skel_dom initial_state"
proof-
  show "invar_1 initial_state"
    by (auto simp: initial_state_def intro!: invar_props_intros)
  show "invar_2 initial_state"
    by (auto simp: initial_state_def intro!: invar_props_intros)
  show "invar_seen_stack_finished initial_state"
    by (auto simp: initial_state_def intro!: invar_props_intros)
  show "invar_visited_through_seen initial_state"
    by (auto simp: initial_state_def hd_of_vwalk_bet''
             elim: vwalk_betE intro!: invar_props_intros)
  show "invar_s_in_stack initial_state"
    by (auto simp: initial_state_def intro!: invar_props_intros)
  show "invar_finished_vsets initial_state"
    by (auto simp: initial_state_def intro!: invar_props_intros)
  show "invar_dfs_tree_seen_1 initial_state"
    by (auto simp: initial_state_def dfs_tree_def intro!: invar_props_intros)
  show "invar_dfs_tree_seen_2 initial_state"
    by (auto simp: initial_state_def dfs_tree_def intro!: invar_props_intros)
  show "invar_cycle_false initial_state"
  proof(intro invar_props_intros, goal_cases)
    case 1
    have "dfs_tree initial_state = {}"
      by (auto simp: dfs_tree_def initial_state_def)
    then show ?case
      using awalk_def
      by (fastforce dest: cycle'_imp_awalk simp: dVs_empty)
  qed
  show "invar_cycle_true initial_state"
    by (auto simp: initial_state_def intro!: invar_props_intros)
  show "invar_seen_reachable initial_state"
  proof(intro invar_props_intros, goal_cases)
    case (1 v)
    then have "v = s"
      by (auto simp: initial_state_def)
    then show ?case
      using s_in_G
      by (auto simp: awalk_Nil_iff intro!: exI[where x = "[]"])
  qed
  show "aux.DFS_skel_dom initial_state"
    by (rule aux_initial_dom)
qed

subsection \<open>Main correctness theorems\<close>

lemma DFS_Aux_correct_1:
  assumes "cycle (aux.DFS_skel initial_state)"
  shows "(\<exists>c. cycle' (Graph.digraph_abs G) c)"
  apply(intro DFS_Aux_correct_1_ret_2[where dfs_aux_state = "aux.DFS_skel initial_state"])
  subgoal
    using ret1_holds[OF initial_state_props(12)] assms initial_state_def
    by force
  subgoal
    using assms
    by blast
  subgoal
    by (auto intro!: invar_holds_intros initial_state_props)
  done

lemma DFS_Aux_correct_2:
  assumes "\<not>cycle (aux.DFS_skel initial_state)"
  shows "\<nexists>c. cycle' ((Graph.digraph_abs G) \<downharpoonright> (t_set (seen (aux.DFS_skel initial_state)))) c"
  apply(intro DFS_Aux_correct_2_ret_1[where dfs_aux_state = "aux.DFS_skel initial_state"])
  subgoal
    using ret2_holds[OF initial_state_props(12)] assms
    by force
  subgoal
    using assms
    by blast
  subgoal
    by (auto intro!: invar_holds_intros initial_state_props)
  subgoal
    by (auto intro!: invar_holds_intros initial_state_props)
  done

lemma DFS_Aux_correct_3:
  assumes "\<not>cycle (aux.DFS_skel initial_state)"
      and "v \<in> t_set (seen (aux.DFS_skel initial_state))"
      and "w \<in> dVs (Graph.digraph_abs G) - t_set (seen (aux.DFS_skel initial_state))"
  shows "(\<nexists>p. awalk (Graph.digraph_abs G) v p w)"
  apply(intro DFS_Aux_correct_3_ret_1[where dfs_aux_state = "aux.DFS_skel initial_state"])
  subgoal
    using ret2_holds[OF initial_state_props(12)] assms
    by force
  subgoal
    using invar_visited_through_seen_holds[OF initial_state_props(12) initial_state_props(1)
      initial_state_props(3) initial_state_props(4)]
    by blast
  subgoal
    using assms
    by blast
  subgoal
    using assms
    by blast
  done

lemma DFS_Aux_correct_4:
  "vset_inv (seen (aux.DFS_skel initial_state))"
  using invar_1_holds
  by (auto intro!: invar_holds_intros initial_state_props elim!: invar_props_elims)

lemma DFS_Aux_correct_5:
  assumes "v \<in> t_set (seen (aux.DFS_skel initial_state))"
  shows "\<exists>p. awalk (Graph.digraph_abs G) s p v"
  apply(intro DFS_Aux_correct_5_ret[where dfs_aux_state = "aux.DFS_skel initial_state"])
  using assms
  by (auto intro!: invar_holds_intros initial_state_props elim!: invar_props_elims)

lemma DFS_Aux_correct_6:
  "s \<in> t_set (seen (aux.DFS_skel initial_state))"
proof-
  from state_rel_1_holds[where dfs_aux_state = "initial_state",
    OF initial_state_props(12) initial_state_props(1)]
  have "t_set (seen initial_state) \<subseteq> t_set (seen (aux.DFS_skel initial_state))"
    by auto
  then show "s \<in> t_set (seen (aux.DFS_skel initial_state))"
    unfolding initial_state_def by auto
qed


end

end

end
