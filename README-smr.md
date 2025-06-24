# Verifying General-Purpose RCU for Reclamation in Relaxed Memory Separation Logic (ROCQ DEVELOPMENT)

This is the formalization of the paper "Verifying General-Purpose RCU for Reclamation in Relaxed Memory Separation Logic".

> Jaehwang Jung, Sunho Park, Janggun Lee, Jeho Yeon, and Jeehoon Kang. 2025. Verifying General-Purpose RCU for Reclamation in Relaxed Memory Separation Logic. Proc. ACM Program. Lang. 9, PLDI, Article 147 (June 2025), 25 pages. https://doi.org/10.1145/3729246

- Full paper: <https://drive.google.com/file/d/1Nl2rpVOuk2yfticSfFFLQJ2C7SNwhivi/view?usp=sharing>
- Artifact (zenodo): <https://doi.org/10.5281/zenodo.15260324>

It is build on top of prior work by Park et al. <sup>(1)</sup>, which is publicly available at this [repository](https://github.com/kaist-cp/relaxed-memory-separation-logic).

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

Compilation may take a significant amount of time (approximately 50 minutes on our desktop machine with a 24-core CPU) and require a large amount of memory (around 30–40 GB).
Please ensure that your system has sufficient memory available before compiling the project.
If the compilation fails due to insufficient memory, try running `make -j1` (or simply `make`), which disables parallel compilation and may reduce memory usage.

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

### ※ Setting up development environments for Rocq

Below are several development environments for Rocq that support interactive proofs.
These are extremely helpful not only for building new projects on top of this work but also for exploring and understanding the current one.
More details (such as font configuration and Unicode input methods) can be found in the [Iris documentation](https://gitlab.mpi-sws.org/iris/iris/-/blob/master/docs/editor.md?ref_type=heads).

* [RocqIDE](https://rocq-prover.org/doc/master/refman/practical-tools/coqide.html)
    * A standalone IDE for Rocq that does not require any external text editor.
* [VsCoq Legacy](https://github.com/rocq-community/vscoq-legacy) (for [Visual Studio Code](https://code.visualstudio.com/))
    1. Install Visual Studio Code (VSCode).
    2. Search for and install the extension "VsCoq Legacy". (The newer "VsCoq" extension may also work, but we have not tested it yet.)
    3. Open `.vscode/settings.json` and add the following configuration:
    ```
    {
      "coqtop.binPath": "./_opam/bin/",
    }
    ```
* [Coqtail](https://github.com/whonore/coqtail) (for [vim](https://www.vim.org/) or [neovim](https://neovim.io/))
* [Proof General](https://proofgeneral.github.io/) (for [emacs](https://www.gnu.org/software/emacs/))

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
(1) the specification of RCU,
(2) the verification of the RAW synchronization pattern,
(3) the verification of data structures that use RCU for memory management, and
(4) the reasoning about reachability for concurrent writers.

To support reusability in other verification projects, we also provide a simple client example in [proof_client.v]
that uses our RCU traversal specification, along with detailed step-by-step comments.

### 1. RCU

Program code of RCU is located at [rcu/code.v], and the two specifications (base, traversal) are both verified against this code.
Note that RCU's code internally uses two data structures located at [code_retired_list.v] and [code_slot_bag_onat.v],
whose proofs are at [proof_retired_list.v] and [proof_slot_bag_onat.v] respectively.

#### Base specification (§3.1)

The table below relates specifications of paper (Fig. 2) with the Rocq development [rcu/base_spec.v].
| Paper                     | Rocq                                              |
| ------------------------- | ------------------------------------------------- |
| Inactive                  | BaseInactive                                      |
| Guard                     | BaseGuard                                         |
| RcuState                  | RcuAuth                                           |
| BlockInfo                 | BlockInfo                                         |
| RetirePerm                | RetirePerm                                        |
| Retired                   | RetiredInfo                                       |
| rcu-register              | RcuDomain_register'                               |
| rcu-retire                | rcu_domain_retire_spec'                           |
| rcu-lock                  | guard_activate_spec'                              |
| rcu-unlock                | guard_deactivate_spec'                            |
| Guard-protect             | Guard_protected'                                  |
| Guard-not-retired         | Guard_not_retired'                                |
| Guard-seen-retired        | Guard_seen_retired' + SeenRetired_RetiredInfo'    |
| Guard-RetirePerm-agree    | Guard_RetirePerm_agree'                           |
| Guard-acc                 | Guard_acc'                                        |

There are additional resources in our Rocq development not introduced in paper.
* `RcuDomain`: contains persistent invariant of RCU
* `SeenRetired`: persistent knowledge that a thread has obtained enough view to get the detachment observation.
    This enables one to get detachment observation not only from the guard's observation (by Guard-seen-retired rule)
    but also through external synchronization.
* `BaseGuardedBlockInfo`: simple wrapper of `BlockInfo` with additional knowledge that the block is protected by the guard.

#### Traversal specification (§3.2)

The table below relates specifications of paper (Fig. 4) with Rocq development [rcu/traversal_spec.v].
| Paper                     | Rocq                          |
| ------------------------- | ----------------------------- |
| Guard                     | Guard                         |
| RcuPointsTo               | RcuPointsTo                   |
| RcuPointedBy              | RcuPointedBy                  |
| Guard-protect-RcuPointsTo | Guard_protect_RcuPointsTo'    |
| Guard-seen-linked         | Guard_seen_linked'            |
| RcuPointsTo-update        | RcuPointsTo_update'           |
| RcuPointsTo-link          | RcuPointsTo_link'             |
| RcuPointedBy-overwritten  | RcuPointedBy_seen_next'       |
| RcuPointedBy-detach       | RcuPointedBy_detach'          |
| rcu-retire-traversal      | rcu_domain_retire_spec'       |
| RcuPointedBy-clean        | RcuPointedBy_clean'           |

### 2. RAW synchronization (§4)

* SC modality: [sc.v]
* `Fence-SC` rule (Fig. 8): See `wp_sc_fence` in [lifting.v]
* `Fence-SC-hist` rule (Fig. 8):
    This rule is proved for each data structure we verified.
    See the lemma `Fence_SC_hist` in [lock/proof_flag_mutex.v], [lock/proof_peterson.v], [rcu/base_proof_def_lemma.v].

#### Flag mutex

* Program code: [lock/code_flag_mutex.v]
* Specification: [lock/spec_flag_mutex.v]
* Proof: [lock/proof_flag_mutex.v]

The table below relates the invariant of the flag mutex (Fig. 8) with its Rocq version (`MutexInternalInv` in [lock/proof_flag_mutex.v]).
Note that the second line of the invariant in Fig. 8 corresponds to `MutexInnerRes` in Rocq.
| Paper      | Rocq ([lock/proof_flag_mutex.v])  |
| ---------- | --------------------------------- |
| flagp      | S: `HistFence_type`, Seen: `Seen` |
| ScHist     | `ScHist`                          |
| acquirable | `acquirable`                      |

Minor differences between the paper and the Rocq formalization are described below:
- Difference in `S` of flagp
    + Paper: S = {0, 1} → Time
    + Rocq: `HistFence_type` is a list of natural numbers of length 2.
            Each element in the list represents the timestamp of the corresponding flag message.
- Difference in `Seen` of flagp
    + Paper: Observation of some view (⊒V) which includes flag messages (V(flag[0]) ≥ t0, V(flag[1]) ≥ t1)
    + Rocq: We use a dedicated separation logic predicate OmoEview<sup>(1)</sup> to express the same concept.
            `OmoEview γa {[ea]}` denotes the observation of a message written at the `i`th flag location,
            which can be uniquely identified by the timestamp in `HistFence_type`.
            Similarly, `OmoEview γb {[eb]}` denotes the observation at the `1-i`th flag location.
- Difference in points-to assertions
    + Paper: We use the atomic points-to assertions (e.g. flags[0] ↦<sub>at</sub> F0)
    + Rocq: We use a wrapper around the original atomic points-to assertions, enriched with an invariant
           that ensures monotonic growth of per-location history, as developed by Park et al.<sup>(1)</sup>.
           The relevant assertions are `OmoAuth` and `append_only_loc` within `MutexInternalInv`.
           Additionally, `omo_write_op omoa` and `omo_write_op omob` represent the lists of memory write events
           to the `i`th and `1-i`th flag locations, respectively.

#### Peterson's mutex

* Program code: [lock/code_peterson.v]
* Specification: [lock/spec_peterson.v]
* Proof: [lock/proof_peterson.v]

The main invariant of the Peterson's mutex is defined in `MutexInternalInv` in [lock/proof_peterson.v].
As in the proof of the flag mutex, `HistFence_type` and `Seen` constitute the SC protocol and uses the SC history asseriton `ScHist`.

#### RCU

The proof of RCU against the base specification are located in the [rcu/] directory, with file names following the pattern `base_proof_*.v`.
The main invariant of RCU (`RcuDomainInternal`), along with key RCU assertions (e.g., `Guard`, `RetirePerm`), is defined in [rcu/base_proof_def_lemma.v].
As in other proofs, `HistFence_type` and `Seen` constitute the SC protocol for RCU, while `ScHist` serves as the SC history assertion.
The remaining components of the invariant are largely based on the prior work by Jung et al.<sup>(2)</sup>,
whose Rocq formalization is available in [this GitHub repository](https://github.com/kaist-cp/smr-verification).

### 3. Library verifications (§3.2)

This Rocq formalization contains library verifications using the traversal specification of RCU.

#### Michael-Scott queue

* Program code: [queue/code_ms_rcu.v]
* Specification: [queue/spec_rcu.v]
* Proof: [queue/proof_ms_rcu.v]

The main invariant of the Michael-Scott queue is defined in `QueueInternalInv` in [queue/proof_ms_rcu.v].
For the head and tail pointers, the `BaseNodeRcuRes` assertion tracks both `RcuPointsTo` and `RcuPointedBy` assertions.
However, for the list nodes, only the `RcuPointedBy` assertions are maintained in `NodePointedBy`,
and we do not need to track `RcuPointsTo` assertions since we do not traverse the list nodes.
The remaining components of the invariant are largely based on the prior work by Park et al.<sup>(1)</sup>.

#### Lock-free linked list

* Program code
    * [harris/code_harris_operations_rcu.v]:
        Template code of main operations of linked list (insert, delete, lookup),
        which can be instantiated with various traversal strategies.
    * [harris/code_harris_find_rcu.v]: Implementation of Harris's traversal strategy
    * [harris/code_harris_michael_find_rcu.v]: Implementation of Harris-Michael's traversal strategy
    * [harris/code_harris_herlihy_shavit_find_rcu.v]: Implementation of wait-free traversal strategy
* Specification: [harris/spec_harris_rcu.v]
* Proof: [harris/proof_harris_rcu.v]
    * This file combines proofs of linked list separated over multiple files.
    * Proof files have names `proof_harris_*_rcu.v`.

The main invariant of the linked list is defined in `HarrisInternalInv` in [harris/proof_harris_def_lemma_rcu.v].
The `LatestPath` assertion maintains the `RcuPointsTo` and `RcuPointedBy` assertions and expresses an invariant on the _latest path_ (corresponding to `L` in the paper),
which is constructed by following the edge with the latest timestamp at each node from the root node.
The `NodeLinkInv` assertion, defined within `NodesInv`, expresses an invariant on every edge in the list and includes the `RcuPointsToSnap` assertion, as described in the paper.

### 4. Reachability for concurrent writers (§5)

The proof of RCU against the traversal specification is in [rcu/traversal_proof.v], which uses the theory of link invariants in [logic/node_link_history.v].
The table below relates the definitions of RCU predicates in the paper with its Rocq version.
| Paper (§5.2)  | Rocq                                              |
| ------------- | ------------------------------------------------- |
| RcuPointedBy  | `RcuPointedBy` (in [rcu/traversal_proof.v])       |
| dead_in       | `dead_in` (in [logic/node_link_history.v])        |
| SeenRemoved   | `SeenDetached` (in [logic/node_link_history.v])   |
| Guard         | `Guard` (in [rcu/traversal_proof.v])              |
| RetirePerm    | `RetirePerm` (in [rcu/traversal_proof.v])         |
| invariant     | `RcuDomainInternal` (in [rcu/traversal_proof.v])  |

## References

1. Sunho Park, Jaewoo Kim, Ike Mulder, Jaehwang Jung, Janggun Lee, Robbert Krebbers, and Jeehoon Kang. 2024. A Proof Recipe for Linearizability in Relaxed Memory Separation Logic. Proc. ACM Program. Lang. 8, PLDI, Article 154 (June 2024), 24 pages. https://doi.org/10.1145/3656384
2. Jaehwang Jung, Janggun Lee, Jaemin Choi, Jaewoo Kim, Sunho Park, and Jeehoon Kang. 2023. Modular Verification of Safe Memory Reclamation in Concurrent Separation Logic. Proc. ACM Program. Lang. 7, OOPSLA2, Article 251 (October 2023), 29 pages. https://doi.org/10.1145/3622827

[Iris]: https://gitlab.mpi-sws.org/iris/iris
[rcu/]: gpfsl-examples/smr/rcu/
[rcu/code.v]: gpfsl-examples/smr/rcu/code.v
[rcu/base_spec.v]: gpfsl-examples/smr/rcu/base_spec.v
[rcu/base_proof.v]: gpfsl-examples/smr/rcu/base_proof.v
[rcu/traversal_spec.v]: gpfsl-examples/smr/rcu/traversal_spec.v
[rcu/traversal_proof.v]: gpfsl-examples/smr/rcu/traversal_proof.v
[rcu/base_proof_def_lemma.v]: gpfsl-examples/smr/rcu/base_proof_def_lemma.v
[code_retired_list.v]: gpfsl-examples/smr/code_retired_list.v
[code_slot_bag_onat.v]: gpfsl-examples/smr/code_slot_bag_onat.v
[proof_retired_list.v]: gpfsl-examples/smr/proof_retired_list.v
[proof_slot_bag_onat.v]: gpfsl-examples/smr/proof_slot_bag_onat.v
[logic/node_link_history.v]: gpfsl-examples/smr/logic/node_link_history.v
[queue/code_ms_rcu.v]: gpfsl-examples/queue/code_ms_rcu.v
[queue/spec_rcu.v]: gpfsl-examples/queue/spec_rcu.v
[queue/proof_ms_rcu.v]: gpfsl-examples/queue/proof_ms_rcu.v
[harris/code_harris_operations_rcu.v]: gpfsl-examples/harris/code_harris_operations_rcu.v
[harris/code_harris_find_rcu.v]: gpfsl-examples/harris/code_harris_find_rcu.v
[harris/code_harris_michael_find_rcu.v]: gpfsl-examples/harris/code_harris_michael_find_rcu.v
[harris/code_harris_herlihy_shavit_find_rcu.v]: gpfsl-examples/harris/code_harris_herlihy_shavit_find_rcu.v
[harris/spec_harris_rcu.v]: gpfsl-examples/harris/spec_harris_rcu.v
[harris/proof_harris_rcu.v]: gpfsl-examples/harris/proof_harris_rcu.v
[harris/proof_harris_def_lemma_rcu.v]: gpfsl-examples/harris/proof_harris_def_lemma_rcu.v
[lock/code_flag_mutex.v]: gpfsl-examples/lock/code_flag_mutex.v
[lock/spec_flag_mutex.v]: gpfsl-examples/lock/spec_flag_mutex.v
[lock/proof_flag_mutex.v]: gpfsl-examples/lock/proof_flag_mutex.v
[lock/code_peterson.v]: gpfsl-examples/lock/code_peterson.v
[lock/spec_peterson.v]: gpfsl-examples/lock/spec_peterson.v
[lock/proof_peterson.v]: gpfsl-examples/lock/proof_peterson.v
[proof_client.v]: gpfsl-examples/smr/proof_client.v
[sc.v]: gpfsl/logic/sc.v
[lifting.v]: gpfsl/logic/lifting.v
