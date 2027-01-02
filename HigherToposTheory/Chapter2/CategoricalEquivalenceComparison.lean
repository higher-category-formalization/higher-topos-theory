/-
The original proof of `HigherToposTheory.rlp_monomorphisms_rightMappingSpaceMap` followed the proof of
`rightFibrations_rightMappingSpaceMap` in
LeanFormalizations/Quasicategories/RightMappingSpaceFibrations.lean at
8ee304188d38b22d3972836a7a7f75c9c4a04c41, with boundary inclusions in place of horns. The
section of a trivial fibration follows the proof of
`hasSimplicialHomotopyInverse_of_rlp_monomorphisms` in
LeanFormalizations/Quasicategories/KanPullbackHomotopyEquivalence.lean at the same revision.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter2.HFinalContractibility
public import HigherToposTheory.Chapter2.RightMappingComparison
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import all HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.RightMappingGeometricCounit
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyTests
import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import all LeanFormalizations.Quasicategories.JoinExtensions
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Shared categorical equivalences are categorical equivalences, given Proposition 2.2.4.1

The shared library tests categorical equivalence by restriction into every quasicategory
(`SSet.categoricalEquivalences`, Joyal's weak categorical equivalences). The Book's
categorical equivalences are those of
[HTT Definition 1.1.5.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)
(`SimplicialMap.IsCategoricalEquivalence`).
[HTT Proposition 2.2.5.8, printed p. 94](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=112)
identifies the two. We prove that every shared equivalence is a Book equivalence, under an
explicit hypothesis: the map of
[HTT Proposition 2.2.4.1, printed p. 88](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=106)
is a geometric weak equivalence for every pair of vertices of every quasicategory. The
hypothesis has the form used in `SimplicialMap.isHFinal_of_isFinal_of_rightMappingComparison`.
It is discharged in `HigherToposTheory.Chapter4.RightMappingComparisonConsequences`. The
converse is not treated here.

The case of a trivial fibration between quasicategories follows the end of step (3) in the
proof of
[HTT Theorem 2.2.5.1, printed pp. 89–91](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=107).
The reduction of a shared equivalence to that case is not the source's. The source deduces
Proposition 2.2.5.8 from the model structure; here the quasicategory replacement and the
shared Brown factorization suffice.

* **Right mapping spaces (unconditional).** A map with the right lifting property against all
  monomorphisms induces maps with the same property on right mapping spaces. A lifting problem
  along a monomorphism `A ⟶ B` becomes one along the joined pushout comparison
  `(B ⋆ ∅) ⨿_{A ⋆ ∅} (A ⋆ Δ[0]) ⟶ B ⋆ Δ[0]`, monic by
  `Quasicategories.mono_of_isPushout_join`. This keeps both prescribed vertices even when `A`
  is empty.
* **Trivial fibrations.** Such a map is surjective on vertices, hence essentially surjective.
  For full faithfulness, the induced map of right mapping spaces is a geometric weak
  equivalence. So is its Q-realization, by naturality of the projection of Proposition 2.2.2.7.
  When the map of Proposition 2.2.4.1 is a geometric weak equivalence at the source and at the
  target, its naturality makes the induced map of coherent Homs a geometric weak equivalence.
* **Shared equivalences.** The shared quasicategory replacement has inner anodyne units, so it
  reduces the claim to quasicategories. There the shared Brown factorization writes the map as
  a section of a trivial fibration followed by a trivial fibration of quasicategories. Both
  trivial fibrations are Book equivalences, and two-out-of-three concludes.

As a corollary, under the same hypothesis every trivial fibration of simplicial sets is a
Book categorical equivalence, as in step (3) of the proof of Theorem 2.2.5.1.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

/-- Postcomposing with a categorical equivalence of quasicategories preserves and reflects
existence of an extension along a monomorphism. The extension in the source has the given
restriction as a literal equality. This is the lifting transfer used on printed p. 113 of the
April 2017 edition of HTT. -/
theorem exists_extension_iff_of_categoricalEquivalence
    {A B K L : SSet.{u}} [K.Quasicategory] [L.Quasicategory]
    (i : A ⟶ B) [Mono i] {q : K ⟶ L} (hq : categoricalEquivalences q) (a : A ⟶ K) :
    (∃ b : B ⟶ K, i ≫ b = a) ↔ ∃ b : B ⟶ L, i ≫ b = a ≫ q := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b ≫ q, by rw [← Category.assoc, hb]⟩
  · rintro ⟨b, hb⟩
    obtain ⟨P, _, s, r, t, hsr, hst, _, ht⟩ := hq.exists_brownFactorization
    have square : CommSq (a ≫ s) i t b := ⟨by rw [Category.assoc, hst, hb]⟩
    obtain ⟨l⟩ := ((ht i (monomorphisms.infer_property _)).sq_hasLift square).exists_lift
    exact ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, Category.assoc, hsr, Category.comp_id]⟩

noncomputable section

/-- The shared form of the next result, in the shared right mapping spaces. -/
private theorem rlp_monomorphisms_sharedRightMappingSpaceMap {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (Quasicategories.rightMappingSpaceMap p x y) := by
  intro A B j hj
  let : Mono j := hj
  refine ⟨fun {f g} sq ↦ ?_⟩
  let I := (⊥_ SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let k : I ⟶ P := initial.to _
  let : Mono k := by
    apply (NatTrans.mono_iff_mono_app k).2
    intro d
    apply (CategoryTheory.mono_iff_injective _).2
    have ini : IsInitial ((⊥_ SSet.{u}).obj d) :=
      IsInitial.isInitialObj ((evaluation _ (Type u)).obj d) _ initialIsInitial
    have empty := (Types.initial_iff_empty _).1 ⟨ini⟩
    exact fun a _ _ ↦ (empty.false a).elim
  let : IsIso (Quasicategories.simplicialJoinInl A I) :=
    Quasicategories.isIso_simplicialJoinInl_initial A
  let : IsIso (Quasicategories.simplicialJoinInl B I) :=
    Quasicategories.isIso_simplicialJoinInl_initial B
  let Q := Functor.PushoutObjObj.ofHasPushout
    (Functor.curry.obj Quasicategories.simplicialJoinBifunctor) j k
  have hMono : Mono Q.ι :=
    Quasicategories.mono_of_isPushout_join j k Q.isPushout.flip Q.inr_ι Q.inl_ι
  let J := Quasicategories.simplicialJoinBifunctor.map (j ×ₘ 𝟙 P)
  let M := Quasicategories.simplicialJoinBifunctor.map (𝟙 B ×ₘ k)
  let x' := p.app (op ⦋0⦌) x
  let y' := p.app (op ⦋0⦌) y
  let fJ := Quasicategories.rightMappingSpaceHomEquiv A x y f
  let gJ := Quasicategories.rightMappingSpaceHomEquiv B x' y' g
  -- The two prescribed maps agree on A ⋆ ∅, which is just A.
  have agree : Quasicategories.simplicialJoinBifunctor.map (j ×ₘ 𝟙 I) ≫
      (SSet.const x : Quasicategories.simplicialJoin B I ⟶ X) =
      Quasicategories.simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ fJ.val := by
    apply (cancel_epi (Quasicategories.simplicialJoinInl A I)).1
    calc
      _ = SSet.const x := by simp only [SSet.comp_const]
      _ = _ := by
        rw [← Category.assoc, Quasicategories.simplicialJoinInl_naturality,
          Category.id_comp, fJ.property.1]
  let s := Q.isPushout.desc (SSet.const x) fJ.val agree
  have hMap : fJ.val ≫ p = J ≫ gJ.val := by
    have h := congrArg (fun m ↦ (Quasicategories.rightMappingSpaceHomEquiv A x' y' m).val) sq.w
    rw [Quasicategories.rightMappingSpaceMap_homEquiv,
      Quasicategories.rightMappingSpaceHomEquiv_naturality] at h
    exact h
  have hBottom : M ≫ gJ.val = SSet.const x' := by
    apply (cancel_epi (Quasicategories.simplicialJoinInl B I)).1
    rw [← Category.assoc, Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      gJ.property.1, SSet.comp_const]
  -- The joined pushout inclusion is monic, so lift the actual glued square.
  have rel : CommSq s Q.ι p gJ.val := ⟨by
    apply Q.isPushout.hom_ext
    · rw [← Category.assoc Q.inl, Q.isPushout.inl_desc, SSet.const_comp,
        ← Category.assoc Q.inl, Q.inl_ι]
      exact hBottom.symm
    · rw [← Category.assoc Q.inr, Q.isPushout.inr_desc, ← Category.assoc Q.inr, Q.inr_ι]
      exact hMap⟩
  obtain ⟨lift⟩ := ((hp Q.ι hMono).sq_hasLift rel).exists_lift
  let l := lift.l
  have hJoin : J ≫ l = fJ.val := by
    calc
      _ = Q.inr ≫ (Q.ι ≫ l) := by rw [← Category.assoc, Q.inr_ι]; rfl
      _ = _ := by rw [lift.fac_left, Q.isPushout.inr_desc]
  have hConstant : M ≫ l = SSet.const x := by
    calc
      _ = Q.inl ≫ (Q.ι ≫ l) := by rw [← Category.assoc, Q.inl_ι]; rfl
      _ = _ := by rw [lift.fac_left, Q.isPushout.inl_desc]
  have hBase : Quasicategories.simplicialJoinInl B P ≫ l = SSet.const x := by
    have h := Quasicategories.simplicialJoinInl_naturality (𝟙 B) k
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, hConstant, SSet.comp_const]
  have hTarget : Quasicategories.simplicialJoinInr B P ≫ l = SSet.const y := by
    have h := Quasicategories.simplicialJoinInr_naturality j (𝟙 P)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, hJoin]
    exact fJ.property.2
  have hDown : l ≫ p = gJ.val := lift.fac_right
  let lJ : { m : Quasicategories.simplicialJoin B P ⟶ X //
      Quasicategories.simplicialJoinInl B P ≫ m = SSet.const x ∧
        Quasicategories.simplicialJoinInr B P ≫ m = SSet.const y } := ⟨l, hBase, hTarget⟩
  let h := (Quasicategories.rightMappingSpaceHomEquiv B x y).symm lJ
  have hh : Quasicategories.rightMappingSpaceHomEquiv B x y h = lJ :=
    Equiv.apply_symm_apply _ _
  refine CommSq.HasLift.mk' ⟨h, ?_, ?_⟩
  · apply (Quasicategories.rightMappingSpaceHomEquiv A x y).injective
    apply Subtype.ext
    rw [Quasicategories.rightMappingSpaceHomEquiv_naturality, hh]
    exact hJoin
  · apply (Quasicategories.rightMappingSpaceHomEquiv B x' y').injective
    apply Subtype.ext
    rw [Quasicategories.rightMappingSpaceMap_homEquiv, hh]
    exact hDown

/-- **Trivial fibrations of right mapping spaces.** A map with the right lifting property
against all monomorphisms induces maps with the same property on the Book right mapping
spaces. No quasicategory hypothesis is needed. This is the fact used at the end of step (3)
in the proof of HTT Theorem 2.2.5.1. -/
theorem rlp_monomorphisms_rightMappingSpaceMap {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap p x y) := by
  let e := rightMappingSpaceIso x y
  let e' := rightMappingSpaceIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  have h : rightMappingSpaceMap p x y =
      e.hom ≫ Quasicategories.rightMappingSpaceMap p x y ≫ e'.inv := by
    rw [← Category.assoc, ← rightMappingSpaceIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [h]
  exact comp_mem _ _ _ (rlp_of_isIso _ _)
    (comp_mem _ _ _ (rlp_monomorphisms_sharedRightMappingSpaceMap hp x y) (rlp_of_isIso _ _))

/-- A map with the right lifting property against all monomorphisms has a section. -/
private theorem exists_section_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) : ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  let A : Y.Subcomplex := ⊥
  have sq : CommSq (Subcomplex.isInitialBot.to X) A.ι p (𝟙 Y) := ⟨Subsingleton.elim _ _⟩
  have := hp A.ι (monomorphisms.infer_property A.ι)
  exact ⟨sq.lift, sq.fac_right⟩

namespace SimplicialMap

/-- A map with the right lifting property against all monomorphisms is surjective on vertices,
so it is essentially surjective in the sense of HTT Definition 1.2.10.1. -/
theorem isEssentiallySurjective_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) : IsEssentiallySurjective p := by
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms hp
  refine Functor.essSurj_of_surj fun d ↦ ?_
  induction d using SSet.HomotopyCategory.rec with
  | mk y =>
    have h : p.app (op ⦋0⦌) (s.app (op ⦋0⦌) y) = y :=
      congrArg (fun g : Y ⟶ Y ↦ g.app (op ⦋0⦌) y) hs
    exact ⟨SSet.HomotopyCategory.mk (s.app (op ⦋0⦌) y), congrArg SSet.HomotopyCategory.mk h⟩

/-- A map with the right lifting property against all monomorphisms is fully faithful in the
sense of HTT Definition 1.2.10.1, provided the map of HTT Proposition 2.2.4.1 is a geometric
weak equivalence for all pairs of vertices of its source and of its target. -/
theorem isFullyFaithful_of_rlp_monomorphisms_of_rightMappingComparison {X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    (hX : ∀ a b : X _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    (hY : ∀ a b : Y _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    IsFullyFaithful p := by
  rw [isFullyFaithful_iff Quasicategories.toKanHomotopyCategory]
  intro x y
  let K := Quasicategories.toKanHomotopyCategory.{u}
  let φ := rightMappingSpaceMap p x y
  have hφ : IsIso (K.map φ) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map φ).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (rlp_monomorphisms_rightMappingSpaceMap hp x y)))
  have proj (A : SSet.{u}) : IsIso (K.map (coherentRightMappingProjection.app A)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (coherentRightMappingProjection_geometricWeakEquivalence A)
  have hRφ : IsIso (K.map (rightMappingRealization.map φ)) := by
    have h : K.map (rightMappingRealization.map φ) ≫ K.map (coherentRightMappingProjection.app _) =
        K.map (coherentRightMappingProjection.app _) ≫ K.map φ := by
      rw [← K.map_comp, ← K.map_comp]
      exact congrArg K.map (coherentRightMappingProjection.naturality φ)
    have : IsIso (K.map (rightMappingRealization.map φ) ≫
        K.map (coherentRightMappingProjection.app _)) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (K.map (coherentRightMappingProjection.app _))
  have hcX : IsIso (K.map (rightMappingComparison x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hX x y)
  have hcY : IsIso (K.map (rightMappingComparison (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hY _ _)
  have h : K.map (rightMappingComparison x y) ≫ K.map (realizedHomMap coherentRealization
      coherentRealizationObjectsIso p (x := x) (y := y) rfl rfl) =
      K.map (rightMappingRealization.map φ) ≫
        K.map (rightMappingComparison (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) := by
    rw [← K.map_comp, ← K.map_comp, rightMappingComparison_naturality]
  have : IsIso (K.map (rightMappingComparison x y) ≫ K.map (realizedHomMap coherentRealization
      coherentRealizationObjectsIso p (x := x) (y := y) rfl rfl)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (K.map (rightMappingComparison x y)) _

/-- **Trivial fibrations, conditionally on HTT Proposition 2.2.4.1 at both ends.** A map with
the right lifting property against all monomorphisms is a categorical equivalence in the sense
of HTT Definition 1.1.5.14, provided the map of Proposition 2.2.4.1 is a geometric weak
equivalence for all pairs of vertices of its source and of its target. -/
theorem isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    (hX : ∀ a b : X _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    (hY : ∀ a b : Y _⦋0⦌, simplicialGeometricWeakEquivalences (rightMappingComparison a b)) :
    IsCategoricalEquivalence p :=
  (isGeometricEquivalence_iff p).2
    ⟨isFullyFaithful_of_rlp_monomorphisms_of_rightMappingComparison hp hX hY,
      isEssentiallySurjective_of_rlp_monomorphisms hp⟩

/-- **Conditional comparison of categorical equivalences, shared to Book.** Assume the map of
HTT Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. Then every map
in the shared `SSet.categoricalEquivalences` is a categorical equivalence in the sense of HTT
Definition 1.1.5.14. This is one direction of HTT Proposition 2.2.5.8. -/
theorem isCategoricalEquivalence_of_categoricalEquivalences
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    IsCategoricalEquivalence f := by
  rw [isCategoricalEquivalence_iff_quasicategoryReplacement_map]
  obtain ⟨P, hP, s, r, t, sr, st, hr, ht⟩ :=
    ((categoricalEquivalences_quasicategoryReplacement_map_iff f).2 hf).exists_brownFactorization
  have hr' : IsCategoricalEquivalence r :=
    isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison hr (H P) (H _)
  have ht' : IsCategoricalEquivalence t :=
    isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison ht (H P) (H _)
  have hs : IsCategoricalEquivalence s := by
    refine hr'.of_postcomp ?_
    rw [sr]
    exact IsCategoricalEquivalence.id _
  rw [← st]
  exact hs.comp ht'

/-- **Trivial fibrations, conditionally on HTT Proposition 2.2.4.1.** Assume the map of
Proposition 2.2.4.1 is a geometric weak equivalence for every quasicategory. Then every map with
the right lifting property against all monomorphisms is a categorical equivalence in the sense
of HTT Definition 1.1.5.14. This is the claim of step (3) in the proof of HTT Theorem 2.2.5.1,
deduced here from the comparison. -/
theorem isCategoricalEquivalence_of_rlp_monomorphisms
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (rightMappingComparison a b))
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    IsCategoricalEquivalence p := by
  rw [← categoricalFibrations_inf_categoricalEquivalences] at hp
  exact isCategoricalEquivalence_of_categoricalEquivalences H p hp.2

/-- The comparison with the hypothesis placed on the first factor `f′` of Proposition
2.2.4.1, that is, Proposition 2.2.3.15 for `S_{/y} → S` at each vertex of each quasicategory. -/
theorem isCategoricalEquivalence_of_categoricalEquivalences_of_fiberToStraightening
    (H : ∀ (S : SSet.{u}) [S.Quasicategory] (a b : S _⦋0⦌),
      simplicialGeometricWeakEquivalences (Quasicategories.Straightening.fiberToStraightening
        coherentRealization coherentRealizationObjectsIso
        (Quasicategories.Straightening.sliceProjection b) a))
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : categoricalEquivalences f) :
    IsCategoricalEquivalence f :=
  isCategoricalEquivalence_of_categoricalEquivalences
    (fun S _ a b ↦ (simplicialGeometricWeakEquivalences_rightMappingComparison_iff a b).2 (H S a b))
    f hf

end SimplicialMap

end

end HigherToposTheory
