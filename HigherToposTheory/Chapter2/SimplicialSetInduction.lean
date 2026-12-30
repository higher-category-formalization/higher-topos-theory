module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# An induction principle for simplicial sets

[HTT Lemma 2.2.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=99) (April 9, 2017,
printed p. 81) shows that a class `U` of simplicial sets contains every simplicial set once
it satisfies five closure conditions:

* (i) `U` is invariant under isomorphism;
* (ii) `U` contains every coproduct of members of `U`;
* (iii) `U` contains every standard simplex `Δ[n]`;
* (iv) if `X → X'` and a monomorphism `X → Y` have pushout `Y'` and `X`, `X'`, `Y` lie in
  `U`, then `Y'` lies in `U`;
* (v) `U` contains the colimit of every sequence `X(0) → X(1) → ⋯` of monomorphisms between
  members of `U`.

The class is a predicate `U : SSet.{u} → Prop`. Coproducts in (ii) are indexed by an arbitrary
`ι : Type u`, the universe in which `SSet.{u}` has coproducts. Condition (v) is asked of the
chosen colimit `colimit F` of a functor `F : ℕ ⥤ SSet.{u}` all of whose maps are monomorphisms.
Given (i), this is the same as asking it of every colimit cocone, and it is the same as asking
only that the maps `F.obj n ⟶ F.obj (n + 1)` be monomorphisms.

The printed proof is followed. By (v) it suffices to treat the skeleta. These are handled by
induction on the dimension, using Mathlib's relative cell structure of `∅ ⊆ X`
(`SSet.relativeCellComplexOfMono`): its stage `d + 1` is the pushout of stage `d` along the
coproduct of the boundary inclusions `∂Δ[d] ⊆ Δ[d]`, one for each nondegenerate `d`-simplex
(`SSet.relativeCellComplexOfMono.isPushout`). The boundary `∂Δ[d]` equals its own stage `d`,
so it lies in `U` by the inductive hypothesis.

The induction on the dimension is stated separately, for a class that is only assumed to be
invariant under isomorphism, to contain the initial simplicial sets and to be closed under
attaching a family of `d`-simplices along their boundaries once `∂Δ[d]` is a member. It is
also stated for a class of simplicial sets over a fixed base `C`, that is of maps `K ⟶ C`.
Proofs that follow the skeletal filtration without having (ii)–(iv) use these forms.

* `skeletonOfMono_eq_top_of_hasDimensionLT`, `skeletonOfMonoIsoOfHasDimensionLT`: a simplicial
  set of dimension `< d` is the stage `d` of the relative cell structure of any map into it.
* `skeletonOfMono_bot_ι`: the stages of the relative cell structure of `∅ ⊆ X` are the
  skeleta of `X`.
* `simplicialSet_induction_over_skeletonOfMono`, `simplicialSet_induction_over_of_hasDimensionLT`:
  induction along cell attachments for a class of simplicial sets over a base.
* `simplicialSet_induction_skeletonOfMono`,
  `simplicialSet_induction_cellAttachment_of_hasDimensionLT`: the same for a class of
  simplicial sets.
* `simplicialSet_induction_skeleton`: under (i)–(iv), every skeleton `X.skeleton d` lies in `U`.
* `simplicialSet_induction_of_hasDimensionLT`: under (i)–(iv), every simplicial set of finite
  dimension lies in `U`.
* `simplicialSet_induction`: **HTT Lemma 2.2.3.5**, under (i)–(v) every simplicial set lies
  in `U`.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open SSet.relativeCellComplexOfMono

/-- A simplicial set of dimension `< d` is the stage `d` of the relative cell structure of
any map into it. -/
theorem skeletonOfMono_eq_top_of_hasDimensionLT {A X : SSet.{u}} (i : A ⟶ X) (d : ℕ)
    [X.HasDimensionLT d] : skeletonOfMono i d = ⊤ := by
  refine (Subcomplex.eq_top_iff_of_hasDimensionLT _ d).2 fun k hk a _ ↦ ?_
  rw [skeletonOfMono_obj_eq_top _ hk]
  exact Set.mem_univ a

/-- A simplicial set of dimension `< d` is isomorphic to the stage `d` of the relative cell
structure of any map into it. The isomorphism is the inclusion of the stage. -/
noncomputable def skeletonOfMonoIsoOfHasDimensionLT {A X : SSet.{u}} (i : A ⟶ X) (d : ℕ)
    [X.HasDimensionLT d] : (skeletonOfMono i d : SSet.{u}) ≅ X :=
  Subcomplex.eqToIso (skeletonOfMono_eq_top_of_hasDimensionLT i d) ≪≫ Subcomplex.topIso X

@[simp]
theorem skeletonOfMonoIsoOfHasDimensionLT_hom {A X : SSet.{u}} (i : A ⟶ X) (d : ℕ)
    [X.HasDimensionLT d] :
    (skeletonOfMonoIsoOfHasDimensionLT i d).hom = (skeletonOfMono i d).ι := by
  rfl

/-- The stage `d` of the relative cell structure of `∅ ⊆ X` is the skeleton `X.skeleton d`. -/
theorem skeletonOfMono_bot_ι (X : SSet.{u}) (d : ℕ) :
    skeletonOfMono (⊥ : X.Subcomplex).ι d = X.skeleton d := by
  have hr : Subcomplex.range (⊥ : X.Subcomplex).ι = ⊥ := Subfunctor.range_ι _
  change Subcomplex.range (⊥ : X.Subcomplex).ι ⊔ X.skeleton d = _
  rw [hr, bot_sup_eq]

/-- The stage `0` of the relative cell structure of `∅ ⊆ X` is initial. -/
noncomputable def isInitialSkeletonOfMonoBotZero (X : SSet.{u}) :
    IsInitial (skeletonOfMono (⊥ : X.Subcomplex).ι 0 : SSet.{u}) :=
  Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex X).isoBot.symm

/-- **Induction along cell attachments, over a base.** Let `C` be a simplicial set and `U` a
class of maps `K ⟶ C` (simplicial sets over `C`) such that:

* `U` is invariant under isomorphism of the source;
* `U` contains every map out of an initial simplicial set;
* if `Y` is obtained from `X` by attaching a family of `d`-simplices along their boundaries
  (a pushout of `∐ ∂Δ[d] ⟶ ∐ Δ[d]` indexed by a type in `Type u`), `p : Y ⟶ C`, every map
  `∂Δ[d] ⟶ C` lies in `U` and the restriction of `p` to `X` lies in `U`, then `p` lies in `U`.

Then for every `p : K ⟶ C` the restriction of `p` to each stage of the relative cell
structure of `∅ ⊆ K`, that is to each skeleton of `K`, lies in `U`.

This is the induction on the dimension in the proof of HTT Lemma 2.2.3.5, for a class that
is not assumed to contain coproducts and standard simplices or to be closed under pushouts
along arbitrary monomorphisms. -/
theorem simplicialSet_induction_over_skeletonOfMono {C : SSet.{u}}
    (U : ∀ ⦃K : SSet.{u}⦄, (K ⟶ C) → Prop)
    (hiso : ∀ {K L : SSet.{u}} (e : K ≅ L) (p : L ⟶ C), U (e.hom ≫ p) → U p)
    (hinitial : ∀ {K : SSet.{u}}, IsInitial K → ∀ p : K ⟶ C, U p)
    (hattach : ∀ (d : ℕ) {ι : Type u} {X Y : SSet.{u}}
      {t : (∐ fun _ : ι ↦ (∂Δ[d] : SSet.{u})) ⟶ X} {r : X ⟶ Y}
      {b : (∐ fun _ : ι ↦ (Δ[d] : SSet.{u})) ⟶ Y},
      IsPushout t (Limits.Sigma.map fun _ : ι ↦ (boundary.{u} d).ι) r b →
      ∀ p : Y ⟶ C, (∀ q : (∂Δ[d] : SSet.{u}) ⟶ C, U q) → U (r ≫ p) → U p)
    (d : ℕ) {K : SSet.{u}} (p : K ⟶ C) :
    U ((skeletonOfMono (⊥ : K.Subcomplex).ι d).ι ≫ p) := by
  induction d generalizing K with
  | zero => exact hinitial (isInitialSkeletonOfMonoBotZero K) _
  | succ d ih =>
    refine hattach d (isPushout (⊥ : K.Subcomplex).ι d) _ (fun q ↦ ?_) ?_
    · exact hiso (skeletonOfMonoIsoOfHasDimensionLT _ d) q (ih q)
    · rw [← Category.assoc]
      exact ih p

/-- **Induction along cell attachments, over a base, in finite dimension.** Under the
hypotheses of `simplicialSet_induction_over_skeletonOfMono`, every map `p : K ⟶ C` whose
source has dimension `< d` lies in `U`. -/
theorem simplicialSet_induction_over_of_hasDimensionLT {C : SSet.{u}}
    (U : ∀ ⦃K : SSet.{u}⦄, (K ⟶ C) → Prop)
    (hiso : ∀ {K L : SSet.{u}} (e : K ≅ L) (p : L ⟶ C), U (e.hom ≫ p) → U p)
    (hinitial : ∀ {K : SSet.{u}}, IsInitial K → ∀ p : K ⟶ C, U p)
    (hattach : ∀ (d : ℕ) {ι : Type u} {X Y : SSet.{u}}
      {t : (∐ fun _ : ι ↦ (∂Δ[d] : SSet.{u})) ⟶ X} {r : X ⟶ Y}
      {b : (∐ fun _ : ι ↦ (Δ[d] : SSet.{u})) ⟶ Y},
      IsPushout t (Limits.Sigma.map fun _ : ι ↦ (boundary.{u} d).ι) r b →
      ∀ p : Y ⟶ C, (∀ q : (∂Δ[d] : SSet.{u}) ⟶ C, U q) → U (r ≫ p) → U p)
    (d : ℕ) {K : SSet.{u}} [K.HasDimensionLT d] (p : K ⟶ C) : U p :=
  hiso (skeletonOfMonoIsoOfHasDimensionLT (⊥ : K.Subcomplex).ι d) p
    (simplicialSet_induction_over_skeletonOfMono U hiso hinitial hattach d p)

/-- **Induction along cell attachments.** Let `U` be a class of simplicial sets that is
invariant under isomorphism, contains the initial simplicial sets, and contains `Y` whenever
`Y` is obtained from a member `X` by attaching a family of `d`-simplices along their
boundaries and `∂Δ[d]` lies in `U`. Then each stage of the relative cell structure of
`∅ ⊆ K`, that is each skeleton of `K`, lies in `U`. -/
theorem simplicialSet_induction_skeletonOfMono (U : SSet.{u} → Prop)
    (hiso : ∀ {X Y : SSet.{u}}, (X ≅ Y) → U X → U Y)
    (hinitial : ∀ {X : SSet.{u}}, IsInitial X → U X)
    (hattach : ∀ (d : ℕ) {ι : Type u} {X Y : SSet.{u}}
      {t : (∐ fun _ : ι ↦ (∂Δ[d] : SSet.{u})) ⟶ X} {r : X ⟶ Y}
      {b : (∐ fun _ : ι ↦ (Δ[d] : SSet.{u})) ⟶ Y},
      IsPushout t (Limits.Sigma.map fun _ : ι ↦ (boundary.{u} d).ι) r b →
      U (∂Δ[d] : SSet.{u}) → U X → U Y)
    (d : ℕ) (K : SSet.{u}) : U (skeletonOfMono (⊥ : K.Subcomplex).ι d) :=
  simplicialSet_induction_over_skeletonOfMono (C := ⊤_ SSet.{u}) (fun K _ ↦ U K)
    (fun e _ h ↦ hiso e h) (fun h _ ↦ hinitial h)
    (fun d _ _ _ _ _ _ sq _ hq h ↦ hattach d sq (hq (terminal.from _)) h)
    d (terminal.from K)

/-- **Induction along cell attachments, in finite dimension.** Under the hypotheses of
`simplicialSet_induction_skeletonOfMono`, every simplicial set of dimension `< d` lies
in `U`. -/
theorem simplicialSet_induction_cellAttachment_of_hasDimensionLT (U : SSet.{u} → Prop)
    (hiso : ∀ {X Y : SSet.{u}}, (X ≅ Y) → U X → U Y)
    (hinitial : ∀ {X : SSet.{u}}, IsInitial X → U X)
    (hattach : ∀ (d : ℕ) {ι : Type u} {X Y : SSet.{u}}
      {t : (∐ fun _ : ι ↦ (∂Δ[d] : SSet.{u})) ⟶ X} {r : X ⟶ Y}
      {b : (∐ fun _ : ι ↦ (Δ[d] : SSet.{u})) ⟶ Y},
      IsPushout t (Limits.Sigma.map fun _ : ι ↦ (boundary.{u} d).ι) r b →
      U (∂Δ[d] : SSet.{u}) → U X → U Y)
    (d : ℕ) (K : SSet.{u}) [K.HasDimensionLT d] : U K :=
  hiso (skeletonOfMonoIsoOfHasDimensionLT (⊥ : K.Subcomplex).ι d)
    (simplicialSet_induction_skeletonOfMono U hiso hinitial hattach d K)

/-- Under conditions (i)–(iv), each stage of the relative cell structure of `∅ ⊆ X` lies
in `U`, by induction along cell attachments. -/
private theorem skeletonOfMono_mem (U : SSet.{u} → Prop)
    (hiso : ∀ {X Y : SSet.{u}}, (X ≅ Y) → U X → U Y)
    (hsigma : ∀ (ι : Type u) (Z : ι → SSet.{u}), (∀ i, U (Z i)) → U (∐ Z))
    (hsimplex : ∀ n : ℕ, U Δ[n])
    (hpushout : ∀ {X X' Y Y' : SSet.{u}} {g : X ⟶ X'} {f : X ⟶ Y} {g' : X' ⟶ Y'}
      {f' : Y ⟶ Y'}, IsPushout g f g' f' → Mono f → U X → U X' → U Y → U Y')
    (d : ℕ) (X : SSet.{u}) : U (skeletonOfMono (⊥ : X.Subcomplex).ι d) := by
  refine simplicialSet_induction_skeletonOfMono U hiso (fun {Y} hY ↦ ?_)
    (fun d ι _ _ _ _ _ sq hB hX ↦ ?_) d X
  · -- The empty coproduct is initial.
    let hE : IsInitial (∐ (PEmpty.elim : PEmpty.{u + 1} → SSet.{u})) :=
      IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ i.elim)
        (fun _ _ ↦ Sigma.hom_ext _ _ fun i ↦ i.elim)
    exact hiso (hE.uniqueUpToIso hY) (hsigma _ _ fun i ↦ i.elim)
  · exact hpushout sq inferInstance (hsigma ι _ fun _ ↦ hB) hX (hsigma ι _ fun _ ↦ hsimplex d)

/-- The induction step of **HTT Lemma 2.2.3.5**. Let `U` be a class of simplicial sets that is
invariant under isomorphism (i), contains every coproduct indexed by a type in `Type u` of
members (ii) and every standard simplex (iii), and contains the pushout of a span of members
whose leg `f` is a monomorphism (iv). Then every skeleton `X.skeleton d`, the subcomplex
generated by the nondegenerate simplices of dimension `< d`, lies in `U`. -/
theorem simplicialSet_induction_skeleton (U : SSet.{u} → Prop)
    (hiso : ∀ {X Y : SSet.{u}}, (X ≅ Y) → U X → U Y)
    (hsigma : ∀ (ι : Type u) (Z : ι → SSet.{u}), (∀ i, U (Z i)) → U (∐ Z))
    (hsimplex : ∀ n : ℕ, U Δ[n])
    (hpushout : ∀ {X X' Y Y' : SSet.{u}} {g : X ⟶ X'} {f : X ⟶ Y} {g' : X' ⟶ Y'}
      {f' : Y ⟶ Y'}, IsPushout g f g' f' → Mono f → U X → U X' → U Y → U Y')
    (X : SSet.{u}) (d : ℕ) : U (X.skeleton d) :=
  hiso (Subcomplex.eqToIso (skeletonOfMono_bot_ι X d))
    (skeletonOfMono_mem U hiso hsigma hsimplex hpushout d X)

/-- **HTT Lemma 2.2.3.5** for simplicial sets of finite dimension, which needs only conditions
(i)–(iv). Let `U` be a class of simplicial sets that is invariant under isomorphism (i),
contains every coproduct indexed by a type in `Type u` of members (ii) and every standard
simplex (iii), and contains the pushout of a span of members whose leg `f` is a monomorphism
(iv). Then every simplicial set of dimension `< d` lies in `U`. -/
theorem simplicialSet_induction_of_hasDimensionLT (U : SSet.{u} → Prop)
    (hiso : ∀ {X Y : SSet.{u}}, (X ≅ Y) → U X → U Y)
    (hsigma : ∀ (ι : Type u) (Z : ι → SSet.{u}), (∀ i, U (Z i)) → U (∐ Z))
    (hsimplex : ∀ n : ℕ, U Δ[n])
    (hpushout : ∀ {X X' Y Y' : SSet.{u}} {g : X ⟶ X'} {f : X ⟶ Y} {g' : X' ⟶ Y'}
      {f' : Y ⟶ Y'}, IsPushout g f g' f' → Mono f → U X → U X' → U Y → U Y')
    (X : SSet.{u}) (d : ℕ) [X.HasDimensionLT d] : U X :=
  hiso (skeletonOfMonoIsoOfHasDimensionLT (⊥ : X.Subcomplex).ι d)
    (skeletonOfMono_mem U hiso hsigma hsimplex hpushout d X)

/-- **HTT Lemma 2.2.3.5.** Let `U` be a class of simplicial sets such that:

* (i) `U` is invariant under isomorphism;
* (ii) `U` contains the coproduct of every family of members indexed by a type in `Type u`;
* (iii) `U` contains every standard simplex `Δ[n]`;
* (iv) for every pushout square with top `g : X ⟶ X'` and monomorphic left leg `f : X ⟶ Y`,
  if `X`, `X'` and `Y` lie in `U`, then the pushout `Y'` lies in `U`;
* (v) for every functor `F : ℕ ⥤ SSet.{u}` whose maps are monomorphisms and whose values lie
  in `U`, the colimit of `F` lies in `U`.

Then every simplicial set lies in `U`. -/
theorem simplicialSet_induction (U : SSet.{u} → Prop)
    (hiso : ∀ {X Y : SSet.{u}}, (X ≅ Y) → U X → U Y)
    (hsigma : ∀ (ι : Type u) (Z : ι → SSet.{u}), (∀ i, U (Z i)) → U (∐ Z))
    (hsimplex : ∀ n : ℕ, U Δ[n])
    (hpushout : ∀ {X X' Y Y' : SSet.{u}} {g : X ⟶ X'} {f : X ⟶ Y} {g' : X' ⟶ Y'}
      {f' : Y ⟶ Y'}, IsPushout g f g' f' → Mono f → U X → U X' → U Y → U Y')
    (hseq : ∀ F : ℕ ⥤ SSet.{u}, (∀ ⦃m n : ℕ⦄ (f : m ⟶ n), Mono (F.map f)) →
      (∀ n, U (F.obj n)) → U (colimit F))
    (X : SSet.{u}) : U X := by
  let S := SSet.relativeCellComplex X
  have hmono : ∀ ⦃m n : ℕ⦄ (f : m ⟶ n), Mono (S.F.map f) := fun _ _ f ↦
    inferInstanceAs
      (Mono (Subcomplex.homOfLE
        ((skeletonOfMono (⊥ : X.Subcomplex).ι).monotone (leOfHom f))))
  exact hiso ((colimit.isColimit S.F).coconePointUniqueUpToIso S.isColimit)
    (hseq S.F hmono fun n ↦ skeletonOfMono_mem U hiso hsigma hsimplex hpushout n X)

end HigherToposTheory
