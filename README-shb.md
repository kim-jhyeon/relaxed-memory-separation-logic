# Verifying Lock-Free Traversals in Relaxed Memory Separation Logic (ROCQ DEVELOPMENT)

This is the formalization for the paper "Verifying Lock-Free Traversals in Relaxed Memory Separation Logic".

- Sunho Park, Jaehwang Jung, Janggun Lee, and Jeehoon Kang. 2025. Verifying Lock-Free Traversals in Relaxed Memory Separation Logic. Proc. ACM Program. Lang. 9, PLDI, Article 149 (June 2025), 25 pages. https://doi.org/10.1145/3729248

- Full paper: <https://drive.google.com/file/d/1cIfG5qH8HRNDf4cMAxYsrpJks7-yZKdE/view?usp=sharing>
- Artifact (zenodo): <https://doi.org/10.5281/zenodo.15195029>

Our proof makes extensive use of [OMO library](gpfsl-examples/omo/) <sup>(1)</sup>, to facilitate easier verification of concurrent libraries in RMC.
For more details on the OMO library, please refer to this paper or [repository](https://github.com/kaist-cp/relaxed-memory-separation-logic).

## Getting Started Guide

There are two options to compile this project:
(1) building on a local machine after installing dependencies, or
(2) using the provided Docker image containing precompiled version of the project with all dependencies installed.

### 1. Building on a local machine

This project is known to compile with Rocq 8.18.0 and a development version of [Iris].

To build it with opam, first install [opam](https://opam.ocaml.org/doc/Install.html) with version ≥ 2.1.2, and then run:
```sh
opam switch create . ocaml-system --no-install
opam repo add coq-released https://coq.inria.fr/opam/released
opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git
opam pin add -n -y coq 8.18.0

make build-dep
```

After installing dependencies, run the following to build the entire project.
```sh
eval $(opam env)
make -jN # N: number of CPU cores of your machine
```

It might take a long time to compile this project (it took around 50 min when running `make -j` on our local machine with 24 cores).
Also, `make -j` will use huge amount of memory (around 40GB of peak memory usage).
So make sure you have enough memory space before compilation.

### 2. Using the provided Docker image

To use the precompiled Docker image (`artifact.tar.gz`), first install the [Docker engine](https://docs.docker.com/engine/install/) and then run:
```sh
sudo docker load -i artifact.tar.gz
sudo docker run -it --name artifact artifact:latest
```

To rebuild the project, run the following command:
```sh
eval $(opam env)
make clean
make -jN # N: number of CPU cores of your machine
```

### ※ Updating dependencies

Run:
```sh
opam update
make build-dep
make clean
```

## Step-by-Step Instructions

In this section, we clarify how this Rocq project is connected to the paper.
Specifically, we explain where and how to find
(1) per-key linearizable history specifications,
(2) model of shadowed-by relation, and
(3-6) verification of examples (linked list, skiplist, concurrent map, and skiplist-based priority queue).

### 1. Per-key linearizable history specifications (§3)

* Linked list: [spec_harris.v]
* Skiplist: [spec_skiplist.v]
* Map: [map/spec_harris.v]
* Priority queue: [spec_priority_queue.v]

Below we explain how our Rocq development matches with the paper.

| Paper (Fig. 5)        | Rocq                                              |
| --------------------- | ------------------------------------------------- |
| Key(l, k, Hₖ)         | `Key` (which has `KeyT Σ` type)                   |
| SeenKey(l, k, Mₖ)     | `SeenKey` (which has `SeenKeyT Σ` type)           |
| Set-Add-Spec          | `harris_insert_spec'`, `skiplist_insert_spec'`    |
| Set-Key-Linearizable  | `Key_Linearizable`                                |
| σ → σ'                | `per_key_step`                                    |

Minor differences between Rocq and paper are described below.
- Difference in `History` and `EventId` types
    + Paper: `History` is a finite map from `EventId` to `Event`, where user can freely decide which type to use for `EventId`.
    + Rocq: `history` (defined in [omo_history.v]) is a list of `omo_event`, and `event_id` (defined in [omo_event.v]) is a natural number corresponding to the index of each event in `history`.
- Difference in transition relation `σ → σ'`
    + Paper: Transition relation takes three parameters (original state `σ`, new state `σ'`, and event `E`).
    + Rocq: Transition relation takes four parameters (original state `st`, new state `st'`, event id `e`, and event `eV`).
            Although we don't use the event id in the definition of transition relation, we included it since it is required to apply the general framework by Park et al. <sup>(1)</sup>
- Difference in the new event generated in the postcondition of each operation
    + Paper: The event view (`eview`) of the new event is exactly the event view in the precondition.
    + Rocq: The event view of the new event additionally includes the new event itself.
            Although this difference does not change the implication of the specification, this minor difference is due to the general framework by Park et al. <sup>(1)</sup>

### 2. Model of the shadowed-by relation (§4.1, §5)

[reachability_base.v] contains the formal definition of the shadowed-by relation and related resources.
[reachability.v] contains high-level abstractions on top of the rules in [reachability_base.v].

The table below compares the predicates (or relation) introduced in the paper and Rocq.
| Paper (Fig. 6)                | Rocq                                      |
| ----------------------------- | ----------------------------------------- |
| shadowed-by relation          | `ShadowedBy` in [reachability_base.v]     |
| pointed-by-edges resource     | `PointedBy` in [reachability_base.v]      |
| SeenRefPath                   | `SeenRefPath` in [reachability.v]         |
| SeenEdge                      | `SeenEdges` in [reachability.v]           |

The table below compares the proof rules introduced in the paper and Rocq.
| Paper (Fig. 6)            | Rocq                                                   |
| ------------------------- | ------------------------------------------------------ |
| shb-no-reverse-hb         | `ShadowedBy_no_reverse_hb` in [reachability.v]         |
| shb-transitive            | `ShadowedBy_trans` in [reachability_base.v]            |
| shb-irreflexive           | `ShadowedBy_irrefl` in [reachability_base.v]           |
| ptb-persist               | `PointedBy_into_PBPersist` in [reachability_base.v]    |
| ptbsnap-get               | `PointedBy_PBSnap_get` in [reachability_base.v]        |
| ptbsnap-shb               | `PointedBy_sorted` in [reachability_base.v]            |
| ptbsnap-valid             | `PBSnap_valid` in [reachability_base.v]                |
| shb-overwrite             | `ShadowedBy_overwrite` in [reachability_base.v]        |
| shb-insert                | `ShadowedBy_insert` in [reachability_base.v]           |
| shb-detach                | `ShadowedBy_detach` in [reachability_base.v]           |
| new-link-to-existing-node | `new_link_to_existing_node` in [reachability_base.v]   |
| new-link-to-new-node      | `new_link_to_new_node` in [reachability_base.v]        |
| SeenRefPath-insert (§4.2) | `SeenRefPath_insert` in [reachability.v]               |

#### Explanation to difference in edge representation
- Paper: each edge is a tuple of `from` node, `to` node, and `time` stamp
- Rocq development:
  + each edge is `Link γn e` where
    * `γn` is a ghost name that identifies each field of a node
    * `e` is an event id for each memory write/read event
  + `from` is identified by `γn`
  + `to` is identified by the actual message stored in the memory. This can be obtained by
    * OmoEinfo γn e eV ∗ ⌜ loc_event_msg eV.(type) = (actual message) ⌝
    * Here, `OmoEinfo` (defined in [omo_preds.v]) is a persistent knowledge that connects
      event id `e` to the event `eV`. So, by looking at the type of the event `eV`,
      it is possible to get the actual message corresponding to the memory event.
  + Comparison of timestamps is expressed with `OmoLt` (<) or `OmoLe` (≤) (defined in [omo_preds.v])

### 3. Verification of lock-free linked lists (§4.2)

- Code
  + [code_harris_operations.v]:
    Contains the implementation of the main operations—allocation (`harris_new`), add (`harris_insert`), remove (`harris_delete`), and contains (`harris_lookup`).
    Note that most of these functions are parameterized by specific traversal strategies (`harris_find`), as listed below:
    * [code_harris_find.v]: Harris strategy<sup>(2)</sup>
    * [code_harris_michael_find.v]: Harris-Michael strategy (corresponding to the find function in Algorithm 1 of the paper)
    * [code_harris_herlihy_shavit_find.v]: Wait-free strategy (corresponding to contains in Algorithm 1 of the paper)
- Specification: [spec_harris.v]
  + Defines the record `harris_spec`, which is the list of specifications that the linked list implementation must satisfy.
    It includes:
    1. The actual program functions (e.g., harris_new)
    2. Key predicates and their properties
    3. Specifications of the operations instantiated with the three traversal strategies
  + This record is eventually constructed in [proof_harris.v], after compiling all the associated proofs, as described later.
- Proof: The proofs are organized across multiple files to enable parallel compilation for speedup. Below is a description of each proof file:
  + [proof_harris_def_lemma.v]:
    Contains main definitions and reusable lemmas used in all the other proofs.
    Notably includes:
    * `HarrisInternalInv`: the main invariant of the linked list
    * `Key`, `SeenKey`: the `Key` and `SeenKey` predicates in Fig. 5
    * `HLoopInvInternal`: the loop invariant used across different traversal strategies
    * `harris_find_spec_*'`: specifications for the traversal strategies
  + [proof_harris_new.v]: Proof of the `harris_new` function (from [code_harris_operations.v])
  + [proof_harris_insert.v]: Proof of the `harris_insert` function (from [code_harris_operations.v])
  + [proof_harris_delete.v]: Proof of the `harris_delete` function (from [code_harris_operations.v])
  + [proof_harris_lookup.v]: Proof of the `harris_lookup` function (from [code_harris_operations.v])
  + [proof_harris_find.v]: Proof of the Harris strategy (from [code_harris_find.v])
  + [proof_harris_michael_find.v]: Proof of the Harris-Michael strategy (from [code_harris_michael_find.v])
  + [proof_harris_herlihy_shavit_find.v]: Proof of the wait-free strategy (from [code_harris_herlihy_shavit_find.v])
  + [proof_harris.v]: Imports all the individual proof files and creates the `harris_spec` record (defined in [spec_harris.v]) to ensure that all specifications are fully verified.

### 4. Verification of lock-free skiplist (§6)

- Code: [code_skiplist.v]
  + Contains the implementation of the main operations—allocation (`skiplist_new`), add (`skiplist_insert`), remove (`skiplist_delete`), and contains (`skiplist_contains`).
- Specification: [spec_skiplist.v]
  + Defines the record `skiplist_spec`, which is the list of specifications that the skiplist implementation must satisfy.
  + As in the case of the linked list, this record is eventually constructed in [proof_skiplist.v].
- Proof: The proofs are organized across multiple files to enable parallel compilation for speedup. Below is a description of each proof file:
  + [proof_skiplist_def_lemma.v]:
    Contains main definitions and reusable lemmas used in all the other proofs.
    Notably includes:
    * `SkipInternalInv`: the main invariant of the skiplist
    * `Key`, `SeenKey`: the `Key` and `SeenKey` predicates in Fig. 5
    * `FindLoopInv*`: loop invariants of various functions
    * `skiplist_find_spec'`: specification of `skiplist_find` function that traverses the list
  + [proof_skiplist_new.v]: Proof of the `skiplist_new` function
  + [proof_skiplist_insert.v]: Proof of the `skiplist_insert` function
  + [proof_skiplist_delete.v]: Proof of the `skiplist_delete` function
  + [proof_skiplist_contains.v]: Proof of the `skiplist_contains` function
  + [proof_skiplist_find.v]: Proof of the `skiplist_find` function
  + [proof_skiplist_node_alloc.v]: Proof of the `node_alloc` function (a helper function used in `skiplist_new` and `skiplist_insert`)
  + [proof_skiplist_delete_upper_level.v]: Proof of the `skiplist_delete_upper_level` function (a helper function used in `skiplist_delete`)
  + [proof_skiplist_insert_next_set.v]: Proof of the `skiplist_insert_next_set` function (a helper function used in `skiplist_insert`)
  + [proof_skiplist.v]: Imports all the individual proof files and creates the `skiplist_spec` record (defined in [spec_skiplist.v]) to ensure that all specifications are fully verified.

### 5. Verification of a map based on lock-free linked lists

We demonstrate that maps can be proved in a similar manner to sets.
The Rocq proofs are organized under the [map/] directory, and their overall structure resembles that of the previous linked list proofs.

### 6. Verification of skiplist-based lock-free priority queue (§A)

To show wide applicability of our specification and proof techniques, we verify the skiplist-based lock-free priority queue <sup>(3; §15.5)</sup>
which has `removeMin()` operation that removes the minimal value currently in the queue.

- Code: [code_priority_queue.v]
  + Contains the implementation of the main operations—allocation (`queue_new`), add (`queue_insert`), and removeMin (`removeMin`).
- Specification: [spec_priority_queue.v]
  + Defines the record `priority_queue_spec`, which is the list of specifications that the priority queue implementation must satisfy.
  + As in the prior cases, this record is eventually constructed in [proof_priority_queue.v].
- Proof: The proofs are organized across multiple files to enable parallel compilation for speedup. Below is a description of each proof file:
  + [proof_queue_def_lemma.v]:
    Contains main definitions and reusable lemmas used in all the other proofs.
    Notably includes:
    * `QueueInternalInv`: the main invariant of the priority queue
    * `Key`, `SeenKey`: the `Key` and `SeenKey` predicates in Fig. 5
    * `FindLoopInv*`: loop invariants of various functions
    * `queue_find_spec'`: specification of `queue_find` function that traverses the list
  + [proof_queue_new.v]: Proof of the `queue_new` function
  + [proof_queue_insert.v]: Proof of the `quue_insert` function
  + [proof_removemin.v]: Proof of the `removeMin` function
  + [proof_queue_find.v]: Proof of the `queue_find` function
  + [proof_queue_delete_upper_level.v]: Proof of the `queue_delete_upper_level` function (a helper function used in `queue_delete`)
  + [proof_queue_delete.v]: Proof of the `queue_delete` function (a helper function used in `removeMin`)
  + [proof_queue_insert_next_set.v]: Proof of the `queue_insert_next_set` function (a helper function used in `queue_insert`)
  + [proof_queue_node_alloc.v]: Proof of the `node_alloc` function (a helper function used in `queue_new` and `queue_insert`)
  + [proof_priority_queue.v]: Imports all the individual proof files and creates the `priority_queue_spec` record (defined in [spec_priority_queue.v]) to ensure that all specifications are fully verified.

We also verified a nontrivial client to demonstrate the strength of our specification.
The proof is located at [proof_client.v].

## References

1. Sunho Park, Jaewoo Kim, Ike Mulder, Jaehwang Jung, Janggun Lee, Robbert Krebbers, and Jeehoon Kang. 2024. A Proof Recipe for Linearizability in Relaxed Memory Separation Logic. Proc. ACM Program. Lang. 8, PLDI, Article 154 (June 2024), 24 pages. https://doi.org/10.1145/3656384
2. Timothy L. Harris. 2001. A Pragmatic Implementation of Non-Blocking Linked-Lists. In Proceedings of the 15th International Conference on Distributed Computing (DISC ’01). Springer-Verlag, Berlin, Heidelberg, 300–314.
3. Maurice Herlihy and Nir Shavit. 2020. The Art of Multiprocessor Programming (2nd. ed.). Morgan Kaufmann Publishers Inc., San Francisco, CA, USA.

[omo_history.v]: gpfsl-examples/omo/omo_history.v
[omo_event.v]: gpfsl-examples/omo/omo_event.v
[omo_preds.v]: gpfsl-examples/omo/omo_preds.v
[reachability_base.v]: gpfsl-examples/omo/reachability_base.v
[reachability.v]: gpfsl-examples/omo/reachability.v
[code_harris_operations.v]: gpfsl-examples/harris/code_harris_operations.v
[code_harris_find.v]: gpfsl-examples/harris/code_harris_find.v
[code_harris_michael_find.v]: gpfsl-examples/harris/code_harris_michael_find.v
[code_harris_herlihy_shavit_find.v]: gpfsl-examples/harris/code_harris_herlihy_shavit_find.v
[spec_harris.v]: gpfsl-examples/harris/spec_harris.v
[proof_harris_def_lemma.v]: gpfsl-examples/harris/proof_harris_def_lemma.v
[proof_harris_new.v]: gpfsl-examples/harris/proof_harris_new.v
[proof_harris_insert.v]: gpfsl-examples/harris/proof_harris_insert.v
[proof_harris_delete.v]: gpfsl-examples/harris/proof_harris_delete.v
[proof_harris_lookup.v]: gpfsl-examples/harris/proof_harris_lookup.v
[proof_harris_find.v]: gpfsl-examples/harris/proof_harris_find.v
[proof_harris_michael_find.v]: gpfsl-examples/harris/proof_harris_michael_find.v
[proof_harris_herlihy_shavit_find.v]: gpfsl-examples/harris/proof_harris_herlihy_shavit_find.v
[proof_harris.v]: gpfsl-examples/harris/proof_harris.v
[code_skiplist.v]: gpfsl-examples/skiplist/code_skiplist.v
[spec_skiplist.v]: gpfsl-examples/skiplist/spec_skiplist.v
[proof_skiplist_def_lemma.v]: gpfsl-examples/skiplist/proof_skiplist_def_lemma.v
[proof_skiplist_new.v]: gpfsl-examples/skiplist/proof_skiplist_new.v
[proof_skiplist_insert.v]: gpfsl-examples/skiplist/proof_skiplist_insert.v
[proof_skiplist_delete.v]: gpfsl-examples/skiplist/proof_skiplist_delete.v
[proof_skiplist_contains.v]: gpfsl-examples/skiplist/proof_skiplist_contains.v
[proof_skiplist_find.v]: gpfsl-examples/skiplist/proof_skiplist_find.v
[proof_skiplist_node_alloc.v]: gpfsl-examples/skiplist/proof_skiplist_node_alloc.v
[proof_skiplist_delete_upper_level.v]: gpfsl-examples/skiplist/proof_skiplist_delete_upper_level.v
[proof_skiplist_insert_next_set.v]: gpfsl-examples/skiplist/proof_skiplist_insert_next_set.v
[proof_skiplist.v]: gpfsl-examples/skiplist/proof_skiplist.v
[map/]: gpfsl-examples/harris/map/
[map/code_harris_operations.v]: gpfsl-examples/harris/map/code_harris_operations.v
[map/code_harris_find.v]: gpfsl-examples/harris/map/code_harris_find.v
[map/code_harris_michael_find.v]: gpfsl-examples/harris/map/code_harris_michael_find.v
[map/code_harris_herlihy_shavit_find.v]: gpfsl-examples/harris/map/code_harris_herlihy_shavit_find.v
[map/spec_harris.v]: gpfsl-examples/harris/map/spec_harris.v
[map/proof_harris_def_lemma.v]: gpfsl-examples/harris/map/proof_harris_def_lemma.v
[map/proof_harris_new.v]: gpfsl-examples/harris/map/proof_harris_new.v
[map/proof_harris_insert.v]: gpfsl-examples/harris/map/proof_harris_insert.v
[map/proof_harris_delete.v]: gpfsl-examples/harris/map/proof_harris_delete.v
[map/proof_harris_lookup.v]: gpfsl-examples/harris/map/proof_harris_lookup.v
[map/proof_harris_find.v]: gpfsl-examples/harris/map/proof_harris_find.v
[map/proof_harris_michael_find.v]: gpfsl-examples/harris/map/proof_harris_michael_find.v
[map/proof_harris_herlihy_shavit_find.v]: gpfsl-examples/harris/map/proof_harris_herlihy_shavit_find.v
[map/proof_harris.v]: gpfsl-examples/harris/map/proof_harris.v
[spec_priority_queue.v]: gpfsl-examples/priority_queue/spec_priority_queue.v
[code_priority_queue.v]: gpfsl-examples/priority_queue/code_priority_queue.v
[proof_queue_def_lemma.v]: gpfsl-examples/priority_queue/proof_queue_def_lemma.v
[proof_queue_new.v]: gpfsl-examples/priority_queue/proof_queue_new.v
[proof_queue_insert.v]: gpfsl-examples/priority_queue/proof_queue_insert.v
[proof_removemin.v]: gpfsl-examples/priority_queue/proof_removemin.v
[proof_queue_delete_upper_level.v]: gpfsl-examples/priority_queue/proof_queue_delete_upper_level.v
[proof_queue_find.v]: gpfsl-examples/priority_queue/proof_queue_find.v
[proof_queue_insert_next_set.v]: gpfsl-examples/priority_queue/proof_queue_insert_next_set.v
[proof_queue_node_alloc.v]: gpfsl-examples/priority_queue/proof_queue_node_alloc.v
[proof_priority_queue.v]: gpfsl-examples/priority_queue/proof_priority_queue.v
[proof_client.v]: gpfsl-examples/priority_queue/proof_client.v
[Iris]: https://gitlab.mpi-sws.org/iris/iris
[opam]: https://opam.ocaml.org/doc/Install.html
