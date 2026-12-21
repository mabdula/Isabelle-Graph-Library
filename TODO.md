Small Changes


- move to_dbltn, or reuse an equivalent definition from Undirected Graphs. 
      (there is to_dbltn in Jarnik Prim, set_of_pair in Pair_Graph_U_Specs, an assumed to_dbltn in Max_Bipartite_Matching)
- intro and elim rule for every definition
- no unnamed contexts in matroids, greedoids
- vwalk_bet and walk_betw: we need to have better names
- Separate session for graphs to LPs
- Unify notion of graph difference, move to graph library
- Unify notion of perfect matching, move to matching session (Berge's lemma now)
- add tsp approximation and complexity


Big Changes

- add Hypergraphs (new representation)
- locales, extensible records, restructure all ADTs with extensible records
- Add adaptor for Wimmer's graph library
- Imperative Implementations
- Scala code export on machine words with checked bounds: refine the exported programs from nat/int to
      uint64 (AFP Native_Word) instead of the trusted 64-bit printing in Imperative/Code_Target_Machine_Int.thy
      (start with BFS, which only uses nat; int weights need a signed layer and overflow bounds for each
      algorithm; Native_Word has no Go target)
- Automation that generates the boilerplate reasoning principles of the recursive functions, which are now
      written by hand for each loop (see the table of lemma names in AI_Style/Library_Style_Guide.md):
      - from the equations of the function: the conditions and updates of the branches (_conds, _condsI, _upd<i>,
        _ret<i>), _cases, _simps, _induct, _domintros, the executable twin _impl and _impl_same
      - from the definition of an invariant: _props, _intro, the preservation goal for each branch, and _holds


