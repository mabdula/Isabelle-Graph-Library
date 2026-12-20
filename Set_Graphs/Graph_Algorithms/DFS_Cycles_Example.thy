(*
  Author: Thomas Ammer
  Author: Mohammad Abdulaziz
*)

theory DFS_Cycles_Example
  imports DFS_Cycles_Aux DFS_Cycles Directed_Set_Graphs.Pair_Graph_RBT
begin

provenance human

global_interpretation \<^marker>\<open>provenance ai_human\<close> dfs_cycle_aux: DFS_Aux where insert = vset_insert and
 sel = sel and vset_empty = vset_empty and diff = vset_diff and
 lookup = lookup and empty = map_empty and delete = delete and isin = isin and t_set = t_set
and update = update and adjmap_inv = adj_inv and vset_delete = vset_delete
and vset_inv = vset_inv and union = vset_union and inter = vset_inter and G = F and
s = s for F s
defines initial_state_aux = dfs_cycle_aux.initial_state
and dfs_aux = dfs_cycle_aux.aux.DFS_skel_impl
and dfs_aux_found = dfs_cycle_aux.aux_found
and neighbourhood = dfs_cycle_aux.Graph.neighbourhood
  using G.Pair_Graph_Specs_axioms RBT.Set2_axioms
  by(auto intro!: DFS_Aux.intro simp add: edge_map_update_def RBT_Set.empty_def adj_inv_def map_empty_def
                                           vset_inv_def)

lemmas \<^marker>\<open>provenance ai_human\<close> dfs_aux_code[code] =
  dfs_cycle_aux.aux.DFS_skel_impl.simps[folded dfs_aux_def[folded dfs_aux_found_def],
    unfolded dfs_cycle_aux.aux_on_found_def dfs_cycle_aux.aux_on_empty_def
      dfs_cycle_aux.aux_on_backtrack_def]

global_interpretation dfs_cycles: DFS_Cycles
  where empty = empty
and delete = delete
and insert = insert_rbt
and isin = isin
and t_set = Tree2.set_tree
and sel = sel
and update = update
and adjmap_inv = M.invar
and vset_empty = Leaf
and vset_delete = delete_rbt
and vset_inv = vset_inv
and union=union_rbt
and inter = inter_rbt
and diff = diff_rbt
and lookup = lookup
and dfs_aux = "\<lambda> s. dfs_aux G (initial_state_aux s)"
and cycle_aux = DFS_dircycle_state.cycle
and seen_aux = DFS_skel_state.seen
and V = V and G = G for V G
defines initial = dfs_cycles.initial_state
and find_cycles_by_dfs = dfs_cycles.DFS_Cycles_impl
  by \<^marker>\<open>provenance ai_human\<close> (unfold_locales, simp_all add: vset_inv_def RBT.set_tree_union RBT.set_tree_inter RBT.set_tree_diff
                                    RBT.bst_union RBT.inv_union RBT.bst_inter RBT.inv_inter
                                    RBT.bst_diff RBT.inv_diff)

definition "edges = [(0::nat, 1::nat), (0, 2), (2, 3), (2,4), (2,1), (1,5), (5,8), (8,7), (7,1),
                     (7,2), (7,4), (4,3), (3,4), (3,3), (9, 8), (8, 1), (4,5), (5,10)]"

definition "G = a_graph edges"

definition "V = foldr (\<lambda> x tree. insert_rbt x  tree) (vertices edges) Leaf"

value edges
value "vertices edges"

value G
value V

value "initial_state_aux (1::nat)"
value "dfs_aux G (initial_state_aux (9::nat))"

value "find_cycles_by_dfs V G initial"

provenance ai_human

text \<open>An undirected triangle: vertices 1,2,3 forming a cycle.
  Represented as a symmetric directed graph (both directions for each edge).\<close>
definition "tri_edges = [(1::nat, 2::nat), (2, 1), (2, 3), (3, 2), (1, 3), (3, 1)]"
definition "G_tri = a_graph tri_edges"

text \<open>A path graph (a tree): 1-2-3-4. No cycle.\<close>
definition "path_edges = [(1::nat, 2::nat), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)]"
definition "G_path = a_graph path_edges"

text \<open>A graph with an undirected cycle of length 4: 1-2-3-4-1.\<close>
definition "quad_edges = [(1::nat, 2::nat), (2, 1), (2, 3), (3, 2),
                          (3, 4), (4, 3), (4, 1), (1, 4)]"
definition "G_quad = a_graph quad_edges"

value tri_edges
value G_tri
value "initial_state_aux (1::nat)"

text \<open>The undirected triangle has a cycle, reported from source 1.\<close>
value "dfs_aux G_tri (initial_state_aux (1::nat))"
value "DFS_dircycle_state.cycle (dfs_aux G_tri (initial_state_aux (1::nat)))"

text \<open>The path graph has no cycle.\<close>
value "DFS_dircycle_state.cycle (dfs_aux G_path (initial_state_aux (1::nat)))"

text \<open>The 4-cycle has a cycle, found from source 1.\<close>
value "DFS_dircycle_state.cycle (dfs_aux G_quad (initial_state_aux (1::nat)))"

text \<open>From source 9 (not in G_tri) we expect the result: no cycle reachable.\<close>
value "DFS_dircycle_state.cycle (dfs_aux G_tri (initial_state_aux (9::nat)))"

provenance human

hide_const G V edges a_graph
hide_const tri_edges path_edges quad_edges G_tri G_path G_quad
end
