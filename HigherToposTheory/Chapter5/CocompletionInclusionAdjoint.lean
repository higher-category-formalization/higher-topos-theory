module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter5.FiniteCoproductCocompletion

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
import HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison

/-!
# Left adjoint to the inclusion `Cat_∞^{𝒦'} ⊆ Cat_∞^{𝒦}` (HTT Corollary 5.3.6.10)

Formalizes [HTT Definition 5.3.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=433) and
[HTT Corollary 5.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=434) (April 9, 2017,
printed pp. 415–416; Hub `#4008`, tracking `#3950`):

1. **Kan-enriched simplicial-nerve left-adjoint criterion and objectwise formula**
   (`exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits`,
   `quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit`):
   - For any simplicial functor `G : B ⟶ A` between locally Kan simplicial categories, if every
     object `a : A` has an object `F₀ a : B` and a unit point
     `u a : 𝟙_ SSet ⟶ (a ⟶[SSet] G.obj (F₀ a))` whose enriched precomposition map
     `G.map (F₀ a) b ≫ eHomWhiskerRight _ (homOf (u a)) (of (G.obj b))` is a simplicial geometric
     weak equivalence for every `b : B`, then the simplicial nerve `N(G) : N(B) ⟶ N(A)` has a
     quasicategory left adjoint `L : N(A) ⟶ N(B)` sending each object vertex `(vtx A).symm a` to a
     vertex isomorphic in `N(B).HomotopyCategory` to `(vtx B).symm (F₀ a)`.
   - Existence is proved by passing to opposite simplicial categories via `NativeCoherentOpposite`,
     applying HTT Proposition 5.2.4.2 (`exists_rightAdjoint_iff_pullback_preservesRepresentability`
     and `preservesRepresentableRightFibrations_iff_pointOvercategories`), testing finality via HTT
     Proposition 4.1.1.8 (`isFinal_iff_rlp_rightFibrationSliceFiberMap`) on homotopy fibers, and
     comparing slice postcomposition with enriched composition via `cylinderPostcomposition_coherent`.
     The objectwise formula is proved for any left adjoint `L` of `N(G)` and any universal unit at
     `a` by comparing the induced homotopy-category adjunction (`IsQuasicategoryLeftAdjoint.nonempty_adjunction`)
     with the path-component equivalence `nerveHomotopyCategoryToComponents`.
2. **The `∞`-categories `Cat_∞^{𝒦}`, comparison with `Cat_∞`, and inclusions `Cat_∞^{𝒦'} ⟶ Cat_∞^{𝒦}`**:
   - `catInfinityColimitSimplicial 𝒦` is the locally Kan simplicial subcategory of
     `catInfinitySimplicial` spanned by quasicategories admitting `𝒦`-indexed colimits and
     `𝒦`-colimit-preserving functors; its simplicial nerve `catInfinityColimit 𝒦` is a
     quasicategory (`quasicategory_catInfinityColimit`).
   - `catInfinityColimitToCatInfinity 𝒦 : catInfinityColimit 𝒦 ⟶ catInfinity` is the canonical
     subcategory inclusion into `Cat_∞` (an isomorphism `catInfinityColimitBotIso` for `𝒦 = ⊥`),
     compatible with `catInfinityColimitInclusion hK : catInfinityColimit 𝒦' ⟶ catInfinityColimit 𝒦`
     for `hK : 𝒦 ≤ 𝒦'` (`catInfinityColimitInclusion_comp_toCatInfinity`).
   - `colimitPreservingHomIso` identifies every Hom Kan complex of `catInfinityColimitSimplicial 𝒦`
     literally with the universe lift of `equivalenceCore (functorsPreservingColimits 𝒦 C D)`.
3. **HTT Definition 5.3.6.5 and Corollary 5.3.6.10**:
   - `colimitDiagrams` reuses `HigherToposTheory.colimitDiagramsIndexedBy` (`𝒦`-indexed colimit
     diagrams in `C`), whose diagram-carrying functors coincide literally with
     `functorsPreservingColimits 𝒦 C D` (`functorsCarryingToColimits_colimitDiagrams`).
   - `simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion`: any free cocompletion
     `IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C) j` yields a universal unit in
     `catInfinityColimitSimplicial 𝒦` inducing a simplicial geometric weak equivalence on every
     Kan mapping space into `D ∈ Cat_∞^{𝒦'}`.
   - `exists_leftAdjoint_catInfinityColimitInclusion` and
     `catInfinityColimitInclusion_leftAdjoint_objIso`: given any same-universe family of free
     cocompletions `P_𝒦^{𝒦'}(C)`, `catInfinityColimitInclusion hK` admits a left adjoint
     `L : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦'` carrying each `C ∈ Cat_∞^{𝒦}` to an
     object equivalent in `Cat_∞^{𝒦'}` to every free cocompletion `P` of `C`.
   - `exists_leftAdjoint_catInfinityColimitInclusion_eq`,
     `presheaf_isUniversalUnit_catInfinityColimit`, and
     `productPreservingPresheaf_isUniversalUnit_catInfinityColimit`: unconditional equality case
     (`𝒦 = 𝒦'`), unconditional presheaf universal unit (`𝒦 = ⊥`, `𝒦' = smallShapes`, HTT Example
     5.3.6.6), and unconditional `P_Σ(C)` relative universal unit (`𝒦 = finiteDiscreteShapes`,
     `𝒦' = smallShapes`, HTT Remark 5.5.8.16(3)).

Scope boundary: HTT Proposition 5.3.6.2 is proved on `origin/main`
(`FreeCocompletionExistence.exists_isFreeCocompletion` and `exists_isFreeCocompletion_lift`),
producing `P` in `SSet.{u + 1}` for `u`-small lifted inputs/relations or in `SSet.{v + 2}` in
general. Because a fixed-universe adjunction `Cat_∞^{𝒦} ⇄ Cat_∞^{𝒦'}` requires `P` in the same
universe `SSet.{u}` as `C` for every `C ∈ Cat_∞^{𝒦}`, `exists_leftAdjoint_catInfinityColimitInclusion`
takes an explicit same-universe family `hFree`.
`HigherToposTheory.Chapter5.LargeCocompletionInclusionAdjoint` supplies this family for large
∞-categories `C : SSet.{u + 1}` and classes of shapes bounded by a cardinal, and proves the
corollary for them as `exists_leftAdjoint_catInfinityColimitInclusion_of_bounded`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open BraidedCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CocompletionInclusionAdjoint

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "N" => simplicialNerveFunctor
local notation "vtx" => coherentNerveVertexEquiv

/-! ### Section 1: Cylinder comparison for edge cones and Kan-enriched nerve left adjoints -/

section PrismToEdgeJoin

private def prismToEdgeOrdinalFun (n : ℕ) : Fin (n + 1) × Fin 3 → Fin (n + 1 + 1 + 1) :=
  fun ⟨i, j⟩ ↦ match j with
    | 0 => ⟨i.val, by omega⟩
    | 1 => ⟨n + 1, by omega⟩
    | 2 => ⟨n + 2, by omega⟩

private def prismToEdgeOrdinalOrderHom (n : ℕ) :
    Fin (n + 1) × Fin 3 →o Fin (n + 1 + 1 + 1) where
  toFun := prismToEdgeOrdinalFun n
  monotone' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    fin_cases b₁ <;> fin_cases b₂
    · exact ha
    · change a₁.val ≤ n + 1; omega
    · change a₁.val ≤ n + 2; omega
    · exact absurd hb (by simp)
    · exact le_rfl
    · change n + 1 ≤ n + 2; omega
    · exact absurd hb (by simp)
    · exact absurd hb (by simp)
    · exact le_rfl

private def prismToEdgeOrdinal (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⊗ Δ[2]) ⟶ Δ[n + 1 + 1] where
  app _ := ↾fun z ↦
    stdSimplex.objMk ((prismToEdgeOrdinalOrderHom n).comp
      ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

private def prismToEdgeJoinStd (n : ℕ) :
    ((Δ[n] : SSet.{u}) ⊗ Δ[2]) ⟶
      LeanFormalizations.Quasicategories.simplicialJoin (Δ[n] : SSet.{u}) Δ[1] :=
  prismToEdgeOrdinal n ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).inv

private theorem stdSimplex_hom_ext_of_vertices {B : SSet.{u}} {m : ℕ}
    {f g : B ⟶ Δ[m]} (h : ∀ a : B _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply stdSimplex.ext
  intro i
  let v := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  have h' := (NatTrans.naturality_apply f v a).symm.trans
    ((h (B.map v a)).trans (NatTrans.naturality_apply g v a))
  exact congrArg (fun z : (Δ[m] : SSet.{u}) _⦋0⦌ ↦ z 0) h'

private theorem stdSimplex_cylinder_hom_ext {B : SSet.{u}} {m : ℕ}
    {f g : B ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[m]}
    (h0 : SSet.ι₀ ≫ f = SSet.ι₀ ≫ g) (h1 : SSet.ι₁ ≫ f = SSet.ι₁ ≫ g) : f = g := by
  apply stdSimplex_hom_ext_of_vertices
  rintro ⟨a, t⟩
  have hcase : t 0 = 0 ∨ t 0 = 1 := by generalize hb : t 0 = b; fin_cases b <;> simp
  rcases hcase with ht | ht
  · have hv : (SSet.ι₀ : B ⟶ B ⊗ Δ[1]).app (op ⦋0⦌) a = (a, t) := by
      apply Prod.ext
      · rfl
      · apply stdSimplex.ext; intro r; fin_cases r; exact ht.symm
    rw [← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) a
  · have hv : (SSet.ι₁ : B ⟶ B ⊗ Δ[1]).app (op ⦋0⦌) a = (a, t) := by
      apply Prod.ext
      · rfl
      · apply stdSimplex.ext; intro r; fin_cases r; exact ht.symm
    rw [← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) a

private theorem prismToEdgeJoinStd_naturality {m n : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
    ((stdSimplex.map k) ▷ (Δ[2] : SSet.{u})) ≫ prismToEdgeJoinStd n =
      prismToEdgeJoinStd m ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map k ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hid : 𝟙 (Δ[1] : SSet.{u}) = stdSimplex.map (𝟙 ⦋1⦌) := (stdSimplex.map_id ⦋1⦌).symm
  rw [hid, LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality,
    Iso.inv_hom_id_assoc]
  apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, τ⟩
  apply stdSimplex.ext; intro i; apply Fin.ext
  have hcase : τ i = 0 ∨ τ i = 1 ∨ τ i = 2 := by generalize hb : τ i = b; fin_cases b <;> simp
  rcases hcase with h0 | h1 | h2
  · change (prismToEdgeOrdinalFun n (k.toOrderHom (a i), τ i)).val =
      ((AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)).toOrderHom
        (prismToEdgeOrdinalFun m (a i, τ i))).val
    rw [h0]
    have hInl : prismToEdgeOrdinalFun m (a i, 0) =
        (AugmentedSimplexCategory.inl' ⦋m⦌ ⦋1⦌).toOrderHom (a i) := by
      apply Fin.ext; change (a i).val = _; simp [AugmentedSimplexCategory.inl'_eval]
    rw [hInl]
    have hcomp : AugmentedSimplexCategory.inl' ⦋m⦌ ⦋1⦌ ≫
        AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌) =
        k ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌ := by
      ext j : 3; simp [AugmentedSimplexCategory.tensorHomOf, AugmentedSimplexCategory.inl'_eval]
    have hpt := congrArg (fun f : ⦋m⦌ ⟶ ⦋n + 1 + 1⦌ ↦ (f.toOrderHom (a i)).val) hcomp
    change (k.toOrderHom (a i)).val = _
    simpa [AugmentedSimplexCategory.inl'_eval] using hpt.symm
  · change (prismToEdgeOrdinalFun n (k.toOrderHom (a i), τ i)).val =
      ((AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)).toOrderHom
        (prismToEdgeOrdinalFun m (a i, τ i))).val
    rw [h1]
    have hInr : prismToEdgeOrdinalFun m (a i, 1) =
        (AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌).toOrderHom 0 := by
      apply Fin.ext; change m + 1 = _; simp [AugmentedSimplexCategory.inr'_eval]
    rw [hInr]
    have hcomp : AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌ ≫
        AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌) =
        (𝟙 ⦋1⦌) ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌ := by
      ext j : 3; simp [AugmentedSimplexCategory.tensorHomOf, AugmentedSimplexCategory.inr'_eval]
    have hpt := congrArg (fun f : ⦋1⦌ ⟶ ⦋n + 1 + 1⦌ ↦ (f.toOrderHom 0).val) hcomp
    change n + 1 = _
    simpa [AugmentedSimplexCategory.inr'_eval] using hpt.symm
  · change (prismToEdgeOrdinalFun n (k.toOrderHom (a i), τ i)).val =
      ((AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌)).toOrderHom
        (prismToEdgeOrdinalFun m (a i, τ i))).val
    rw [h2]
    have hInr : prismToEdgeOrdinalFun m (a i, 2) =
        (AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌).toOrderHom 1 := by
      apply Fin.ext; change m + 2 = _; simp [AugmentedSimplexCategory.inr'_eval]
    rw [hInr]
    have hcomp : AugmentedSimplexCategory.inr' ⦋m⦌ ⦋1⦌ ≫
        AugmentedSimplexCategory.tensorHomOf k (𝟙 ⦋1⦌) =
        (𝟙 ⦋1⦌) ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌ := by
      ext j : 3; simp [AugmentedSimplexCategory.tensorHomOf, AugmentedSimplexCategory.inr'_eval]
    have hpt := congrArg (fun f : ⦋1⦌ ⟶ ⦋n + 1 + 1⦌ ↦ (f.toOrderHom 1).val) hcomp
    change n + 2 = _
    simpa [AugmentedSimplexCategory.inr'_eval] using hpt.symm

private theorem prismToEdgeJoinStd_face2 (n : ℕ) :
    ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ prismToEdgeJoinStd n =
      (β_ (Δ[n] : SSet.{u}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[n] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply stdSimplex_cylinder_hom_ext
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₀ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[n] from
        LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).1,
      Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change (a i).val = ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌).toOrderHom (a i)).val
    simp [AugmentedSimplexCategory.inl'_eval]
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₁ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[n] from
        LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).2,
      Category.assoc, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change n + 1 = ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 0).val
    simp [AugmentedSimplexCategory.inr'_eval]

private theorem prismToEdgeJoinStd_face1 (n : ℕ) :
    ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ prismToEdgeJoinStd n =
      (β_ (Δ[n] : SSet.{u}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[n] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply stdSimplex_cylinder_hom_ext
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₀ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[n] from
        LeanFormalizations.Quasicategories.ι₀_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).1,
      Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change (a i).val = ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋1⦌).toOrderHom (a i)).val
    simp [AugmentedSimplexCategory.inl'_eval]
  · rw [← Category.assoc, ← Category.assoc,
      show SSet.ι₁ ≫ (β_ (Δ[n] : SSet.{u}) Δ[1]).hom =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[n] from
        LeanFormalizations.Quasicategories.ι₁_braiding_eq_leftCylinderEndpoint (Δ[n] : SSet.{u}),
      ← Category.assoc _ (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n),
      (LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_endpoints n).2,
      Category.assoc, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change n + 2 = ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 1).val
    simp [AugmentedSimplexCategory.inr'_eval]

private theorem prismToEdgeJoinStd_face0 (n : ℕ) :
    ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoinStd n =
      snd (Δ[n] : SSet.{u}) Δ[1] ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[n] : SSet.{u}) Δ[1] := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} n 1).hom).1
  simp only [prismToEdgeJoinStd, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply stdSimplex_cylinder_hom_ext
  · apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change (prismToEdgeOrdinalFun n (a i, (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0)).val =
      ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 0).val
    have h0 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 1 := rfl
    rw [h0]
    simp [prismToEdgeOrdinalFun, AugmentedSimplexCategory.inr'_eval]
  · apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.ext; intro i; apply Fin.ext
    change (prismToEdgeOrdinalFun n (a i, (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1)).val =
      ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋1⦌).toOrderHom 1).val
    have h1 : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1 = 2 := rfl
    rw [h1]
    simp [prismToEdgeOrdinalFun, AugmentedSimplexCategory.inr'_eval]

private def prismToEdgeJoin (B : SSet.{u}) :
    B ⊗ (Δ[2] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin B Δ[1] where
  app d := ↾fun z ↦
    (prismToEdgeJoinStd d.unop.len ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (SSet.yonedaEquiv.symm z.1 ×ₘ 𝟙 (Δ[1] : SSet.{u}))).app d
      (SSet.yonedaEquiv (𝟙 (Δ[d.unop.len] : SSet.{u})), z.2)
  naturality d e k := by
    obtain ⟨⟨n⟩⟩ := d
    obtain ⟨⟨m⟩⟩ := e
    apply ConcreteCategory.hom_ext
    rintro ⟨a, τ⟩
    have hy : SSet.yonedaEquiv.symm (B.map k a) = stdSimplex.map k.unop ≫ SSet.yonedaEquiv.symm a :=
      (SSet.yonedaEquiv_symm_naturality_left k.unop a).symm
    have hmap : prismToEdgeJoinStd m ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm (B.map k a) ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
        ((stdSimplex.map k.unop) ▷ (Δ[2] : SSet.{u})) ≫ prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
      rw [hy]
      have hm : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          ((stdSimplex.map k.unop ≫ SSet.yonedaEquiv.symm a) ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.map k.unop ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u})) := by
        rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
      rw [hm, ← Category.assoc, ← prismToEdgeJoinStd_naturality k.unop, Category.assoc]
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋m⦌))
      ((SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})), (Δ[2] : SSet.{u}).map k τ) :
        ((Δ[m] : SSet.{u}) ⊗ Δ[2]) _⦋m⦌)
    refine hpt.trans ?_
    have hnat := NatTrans.naturality_apply
      (prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u}))) k
      ((SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), τ) : ((Δ[n] : SSet.{u}) ⊗ Δ[2]) _⦋n⦌)
    refine Eq.trans ?_ hnat
    have harg : ((stdSimplex.map k.unop ▷ (Δ[2] : SSet.{u})).app (op ⦋m⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})), (Δ[2] : SSet.{u}).map k τ) :
        ((Δ[n] : SSet.{u}) ⊗ Δ[2]) _⦋m⦌) =
        ((Δ[n] : SSet.{u}) ⊗ Δ[2]).map k (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})), τ) := by
      apply Prod.ext
      · change (stdSimplex.map k.unop).app (op ⦋m⦌) (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) =
          (Δ[n] : SSet.{u}).map k (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, ← Category.comp_id (stdSimplex.map k.unop)]
        exact (SSet.yonedaEquiv_naturality k.unop (𝟙 (Δ[n] : SSet.{u}))).symm
      · rfl
    exact congrArg
      ((prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.yonedaEquiv.symm a ×ₘ 𝟙 (Δ[1] : SSet.{u}))).app (op ⦋m⦌)) harg

private theorem cylinderFamilyPrism_const_rightMapping {B S : SSet.{u}} {x y : S _⦋0⦌}
    (v : (LeanFormalizations.Quasicategories.rightMappingSpace x y) _⦋0⦌) :
    cylinderFamilyPrism
      (SSet.const v ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x y :
        B ⟶ LeanFormalizations.Quasicategories.cylinderMappingFiber x y) =
      snd B Δ[1] ≫
        SSet.yonedaEquiv.symm
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y v).edge := by
  have hc : (SSet.const v : B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) =
      stdSimplex.isTerminalObj₀.from B ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [hc, Category.assoc, cylinderFamilyPrism_precomp]
  have h0 : cylinderFamilyPrism (SSet.yonedaEquiv.symm v ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x y) =
      snd (Δ[0] : SSet.{u}) Δ[1] ≫
        SSet.yonedaEquiv.symm
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y v).edge := by
    rw [cylinderFamilyPrism, LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber_computation]
    have hcomp := LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_zero_comp_std.{u}
    have hcyl : LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin.{u} 0 =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hcomp]
    rw [hcyl, Category.assoc, ← Category.assoc (β_ (Δ[0] : SSet.{u}) Δ[1]).hom]
    have hβ : (β_ (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ fst Δ[1] Δ[0] = snd Δ[0] Δ[1] := by
      simp
    rw [hβ]
    have hv : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y
          (SSet.yonedaEquiv.symm v)).val =
        SSet.yonedaEquiv.symm
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv x y v).edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hv]
  rw [h0, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]

private abbrev overEdgeSrc {X : SSet.{u}} (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge x e ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace x y :=
  LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (1 : Fin 2))
    (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)) x

private abbrev overEdgeTgt {X : SSet.{u}} (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge x e ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace x z :=
  LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ (0 : Fin 2))
    (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)) x

/-- Every fixed-source cone over an edge `e : y ⟶ z` in a quasicategory `X` produces a
`CylinderFamilyTriangle` comparing `overEdgeTgt` with `cylinderPostcomposition` in
`toKanHomotopyCategory`. -/
private theorem rightMappingSpaceOverEdge_cylinderPostcomposition {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌}
    (v : (LeanFormalizations.Quasicategories.rightMappingSpace y z) _⦋0⦌) :
    let e := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv y z v
    LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (overEdgeTgt x e ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x z) =
      LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (lift
            (overEdgeSrc x e ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x y)
            (SSet.const v ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber y z) ≫
          cylinderPostcomposition x y z) := by
  let e := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv y z v
  let B := LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge x e
  let p : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  let adj := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{u})
  let uW : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[1] : SSet.{u})).obj B ⟶
      Under.mk p :=
    (adj.homEquiv B (Under.mk p)).symm
      (pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p) (SSet.const x))
  let W : LeanFormalizations.Quasicategories.simplicialJoin B (Δ[1] : SSet.{u}) ⟶ X := uW.right
  have hW_inr : LeanFormalizations.Quasicategories.simplicialJoinInr B (Δ[1] : SSet.{u}) ≫ W = p :=
    Under.w uW
  have hW_face (w : X _⦋0⦌) (i : Fin 2)
      (h : stdSimplex.δ i ≫ p = SSet.const w)
      (g : B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x w)
      (hg : g ≫ pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const w))
          (SSet.const x) =
        pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p) (SSet.const x) ≫
          LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict (stdSimplex.δ i) p ≫
          eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions h)) :
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 B ×ₘ stdSimplex.δ i) ≫ W =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B x w g).val := by
    have hRes : ∀ {q' : (Δ[0] : SSet.{u}) ⟶ X} (hq : stdSimplex.δ i ≫ p = q')
        (m : B ⟶ LeanFormalizations.Quasicategories.leftJoinExtensions q')
        (hm : m = pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p)
            (SSet.const x) ≫
            LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict (stdSimplex.δ i) p ≫
            eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hq)),
        (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
          B (Under.mk q')).symm m).right =
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 B ×ₘ stdSimplex.δ i) ≫ W := by
      rintro _ rfl m hm
      rw [hm, eqToHom_refl, Category.comp_id]
      have hUW : pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p)
          (SSet.const x) =
          (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{u})).homEquiv
            B (Under.mk p) uW :=
        ((adj.homEquiv B (Under.mk p)).apply_symm_apply _).symm
      have hRestr := LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_homEquiv
        (stdSimplex.δ i) p uW
      rw [hUW, hRestr, Equiv.symm_apply_apply]
      rfl
    exact (hRes h (g ≫ pullback.fst _ _) hg).symm
  have hSrcFst :
      overEdgeSrc x e ≫
        pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const y))
          (SSet.const x) =
      pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p) (SSet.const x) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict (stdSimplex.δ (1 : Fin 2)) p ≫
        eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))) :=
    LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst _ _ _
  have hTgtFst :
      overEdgeTgt x e ≫
        pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const z))
          (SSet.const x) =
      pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p) (SSet.const x) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict (stdSimplex.δ (0 : Fin 2)) p ≫
        eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z))) :=
    LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst _ _ _
  have hW_src := hW_face y 1 (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))
    (overEdgeSrc x e) hSrcFst
  have hW_tgt := hW_face z 0 (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z))
    (overEdgeTgt x e) hTgtFst
  have hEdgeFace : ∀ {w : X _⦋0⦌}
      (g : B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x w)
      (j : Fin 3) (i : Fin 2)
      (hj : ∀ n : ℕ, ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ j) ≫ prismToEdgeJoinStd n =
        (β_ (Δ[n] : SSet.{u}) Δ[1]).hom ≫
          LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 (Δ[n] : SSet.{u}) ×ₘ stdSimplex.δ i))
      (hWi : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 B ×ₘ stdSimplex.δ i) ≫ W =
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B x w g).val),
      (B ◁ stdSimplex.δ j) ≫ prismToEdgeJoin B ≫ W =
        cylinderFamilyPrism (g ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x w) := by
    intro w g j i hj hWi
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
    let k : (Δ[n] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm a
    let idn := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
    have hL : ((B ◁ stdSimplex.δ j) ≫ prismToEdgeJoin B ≫ W).app (op ⦋n⦌) (a, t) =
        (((Δ[n] : SSet.{u}) ◁ stdSimplex.δ j) ≫ prismToEdgeJoinStd n ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W).app
            (op ⦋n⦌) (idn, t) := rfl
    have hmap : ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ j) ≫ prismToEdgeJoinStd n ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W =
        cylinderFamilyPrism ((k ≫ g) ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x w) := by
      rw [← Category.assoc ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ j), hj n, Category.assoc,
        Category.assoc, ← Category.assoc
          (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ i)),
        ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      have hfac : (k ×ₘ stdSimplex.δ i) =
          (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (𝟙 B ×ₘ stdSimplex.δ i) := by
        rw [prod_comp, Category.comp_id, Category.id_comp]
      rw [hfac, CategoryTheory.Functor.map_comp, Category.assoc, hWi]
      change (β_ (Δ[n] : SSet.{u}) Δ[1]).hom ≫
        LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin n ≫
        ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).map k).right ≫
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv B x w g).val = _
      rw [← LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality x w k g,
        cylinderFamilyPrism]
      exact congrArg ((β_ (Δ[n] : SSet.{u}) Δ[1]).hom ≫ ·)
        (LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber_computation x w (k ≫ g)).symm
    have hpt1 := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋n⦌))
      ((idn, t) : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌)
    have hcyl := cylinderFamilyPrism_precomp k
      (g ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x w)
    rw [← Category.assoc k] at hcyl
    have hpt2 := ConcreteCategory.congr_hom (NatTrans.congr_app hcyl (op ⦋n⦌))
      ((idn, t) : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌)
    refine hL.trans (hpt1.trans (hpt2.trans ?_))
    change (cylinderFamilyPrism (g ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x w)).app
        (op ⦋n⦌) (k.app (op ⦋n⦌) idn, t) = _
    rw [SSet.yonedaEquiv_symm_app_id]
  let tri : CylinderFamilyTriangle
      (overEdgeSrc x e ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x y)
      (SSet.const v ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber y z)
      (overEdgeTgt x e ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber x z) :=
    { triangle := prismToEdgeJoin B ≫ W
      edge₀₁ := hEdgeFace _ 2 1 prismToEdgeJoinStd_face2 hW_src
      edge₁₂ := by
        rw [cylinderFamilyPrism_const_rightMapping v]
        apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, t⟩
        let k : (Δ[n] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm a
        let idn := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
        have h0 : ((B ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoin B ≫ W).app (op ⦋n⦌) (a, t) =
            (((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoinStd n ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W).app
                (op ⦋n⦌) (idn, t) := rfl
        have hmap : ((Δ[n] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToEdgeJoinStd n ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ W =
            snd (Δ[n] : SSet.{u}) Δ[1] ≫ p := by
          rw [← Category.assoc ((Δ[n] : SSet.{u}) ◁ _), prismToEdgeJoinStd_face0, Category.assoc,
            ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
            LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp, hW_inr]
        have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hmap (op ⦋n⦌))
          ((idn, t) : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) _⦋n⦌)
        exact h0.trans hpt
      edge₀₂ := hEdgeFace _ 1 0 prismToEdgeJoinStd_face1 hW_tgt }
  dsimp only
  rw [← CylinderTargetLift.ofTriangle_result tri, (CylinderTargetLift.ofTriangle tri).result_class]

end PrismToEdgeJoin

private theorem coherentHomToRightMapping_weq {C : SmallSimplicialCategory.{u}} (x y : C)
    (h : (x ⟶[SSet.{u}] y).KanComplex) :
    simplicialGeometricWeakEquivalences (coherentHomToRightMapping x y) := by
  let : (x ⟶[SSet.{u}] y).KanComplex := h
  have hq := LeanFormalizations.Quasicategories.isIso_map_projectionMate
    coherentRightMappingAdjunction coherentRightMappingProjection
    isIso_map_coherentRightMappingProjection (x ⟶[SSet.{u}] y)
  unfold coherentHomToRightMapping
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hq)
    (MorphismProperty.of_isIso _ _)

private theorem coherentHomToCylinder_naturality {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (x y : C) :
    F.map x y ≫ coherentHomToCylinder (F.obj x) (F.obj y) =
      coherentHomToCylinder x y ≫
        LeanFormalizations.Quasicategories.cylinderMappingFiberMap ((N).map F)
          ((vtx C).symm x) ((vtx C).symm y) ≫
        eqToHom (by rw [nerveMap_vertex_of_object F x, nerveMap_vertex_of_object F y]) := by
  have hx : ((N).map F).app (op ⦋0⦌) ((vtx C).symm x) = (vtx D).symm (F.obj x) :=
    nerveMap_vertex_of_object F x
  have hy : ((N).map F).app (op ⦋0⦌) ((vtx C).symm y) = (vtx D).symm (F.obj y) :=
    nerveMap_vertex_of_object F y
  apply (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv
    ((vtx D).symm (F.obj x)) ((vtx D).symm (F.obj y))).injective
  apply Subtype.ext
  apply (cancel_epi (β_ (x ⟶[SSet.{u}] y) (Δ[1] : SSet.{u})).hom).1
  change cylinderFamilyPrism (F.map x y ≫ coherentHomToCylinder (F.obj x) (F.obj y)) =
    cylinderFamilyPrism (coherentHomToCylinder x y ≫
      LeanFormalizations.Quasicategories.cylinderMappingFiberMap ((N).map F)
        ((vtx C).symm x) ((vtx C).symm y) ≫ eqToHom _)
  rw [cylinderFamilyPrism_precomp]
  change (F.map x y ▷ Δ[1]) ≫ coherentHomCylinder (F.obj x) (F.obj y) = _
  rw [coherentHomCylinder_naturality]
  have hEq : ∀ {a b : ((N).obj D) _⦋0⦌} (ha : ((N).map F).app (op ⦋0⦌) ((vtx C).symm x) = a)
      (hb : ((N).map F).app (op ⦋0⦌) ((vtx C).symm y) = b),
      cylinderFamilyPrism (coherentHomToCylinder x y ≫
        LeanFormalizations.Quasicategories.cylinderMappingFiberMap ((N).map F)
          ((vtx C).symm x) ((vtx C).symm y) ≫ eqToHom (by rw [ha, hb])) =
        coherentHomCylinder x y ≫ (N).map F := by
    rintro _ _ rfl rfl
    simp only [eqToHom_refl, Category.comp_id]
    rw [cylinderFamilyPrism, LeanFormalizations.Quasicategories.cylinderMappingFiberMap_homEquiv]
    rfl
  exact (hEq hx hy).symm

private def enrichedOppositeFunctor {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) : NativeCoherentOpposite.O C ⟶ NativeCoherentOpposite.O D where
  obj x := op (F.obj x.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ F.map z.unop x.unop =
      (F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫
        eComp SSet.{u} (op (F.obj x.unop)) (op (F.obj y.unop)) (op (F.obj z.unop))
    rw [eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp]
    exact (braiding_naturality_assoc _ _ _).symm

private def enrichedUnopFunctor {C D : SmallSimplicialCategory.{u}}
    (F : NativeCoherentOpposite.O C ⟶ NativeCoherentOpposite.O D) : C ⟶ D where
  obj x := (F.obj (op x)).unop
  map x y := F.map (op y) (op x)
  map_id x := F.map_id (op x)
  map_comp x y z := by
    have h := F.map_comp (op z) (op y) (op x)
    rw [eComp_op_eq, Category.assoc, tensorHom_eComp_op_eq] at h
    exact (cancel_epi (β_ _ _).hom).mp h

private def enrichedOppositeEquiv {C D : SmallSimplicialCategory.{u}} :
    (C ⟶ D) ≃ (NativeCoherentOpposite.O C ⟶ NativeCoherentOpposite.O D) where
  toFun := enrichedOppositeFunctor
  invFun := enrichedUnopFunctor
  left_inv _ := rfl
  right_inv _ := rfl

private def nerveOppositeSimplexEquiv (B : SmallSimplicialCategory.{u}) (d : SimplexCategory) :
    ((N).obj B).op.obj (op d) ≃ ((N).obj (NativeCoherentOpposite.O B)).obj (op d) :=
  (Equiv.refl _).trans (enrichedOppositeEquiv.trans
    { toFun := fun x ↦ (NativeCoherentOpposite.revForward d).comp SSet.{u} x
      invFun := fun x ↦ (NativeCoherentOpposite.revBack d).comp SSet.{u} x
      left_inv := by
        intro x
        change ((NativeCoherentOpposite.stdOppositeIso d).inv ≫
          (NativeCoherentOpposite.stdOppositeIso d).hom).comp SSet.{u} x = x
        rw [Iso.inv_hom_id]
        rfl
      right_inv := by
        intro x
        change ((NativeCoherentOpposite.stdOppositeIso d).hom ≫
          (NativeCoherentOpposite.stdOppositeIso d).inv).comp SSet.{u} x = x
        rw [Iso.hom_inv_id]
        rfl })

private def nerveOppositeIso (B : SmallSimplicialCategory.{u}) :
    ((N).obj B).op ≅ (N).obj (NativeCoherentOpposite.O B) :=
  NatIso.ofComponents (fun d ↦ (nerveOppositeSimplexEquiv B d.unop).toIso) (by
    intro d e f
    ext z
    change (nerveOppositeSimplexEquiv B e.unop) (((N).obj B).op.map f z) =
      ((N).obj (NativeCoherentOpposite.O B)).map f (nerveOppositeSimplexEquiv B d.unop z)
    rw [SSet.op_map]
    let g := f.unop
    have h := NativeCoherentOpposite.stdOpposite_natural (SimplexCategory.rev.map g)
    rw [SimplexCategory.rev_map_rev_map] at h
    change (NativeCoherentOpposite.revForward e.unop ≫
        NativeCoherentOpposite.enrichedOp.map
          (cosimplicialThickening.map (SimplexCategory.rev.map g))).comp SSet.{u}
          (enrichedOppositeFunctor (SSet.opObjEquiv z)) =
      (cosimplicialThickening.map g ≫ NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
        (enrichedOppositeFunctor (SSet.opObjEquiv z))
    exact congrArg (fun k : cosimplicialThickening.obj e.unop ⟶
        NativeCoherentOpposite.O (cosimplicialThickening.obj d.unop) ↦
      k.comp SSet.{u} (enrichedOppositeFunctor (SSet.opObjEquiv z))) h.symm)

private theorem nerveOppositeIso_naturality {A B : SmallSimplicialCategory.{u}}
    (G : B ⟶ A) :
    SSet.opFunctor.map ((N).map G) ≫ (nerveOppositeIso A).hom =
      (nerveOppositeIso B).hom ≫ (N).map (NativeCoherentOpposite.opHom G) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor ((SSet.opObjEquiv s).comp SSet.{u} G)) =
    ((NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
      (enrichedOppositeFunctor (SSet.opObjEquiv s))).comp SSet.{u}
      (NativeCoherentOpposite.opHom G)
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ ?_)
  simp [EnrichedFunctor.comp, enrichedOppositeFunctor, NativeCoherentOpposite.opHom]

/-- Pointwise finality step for `exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits`:
for each object `a : A`, the universal unit `u_a : 𝟙_ SSet ⟶ (a ⟶[SSet] G.obj b_a)` produces a
final vertex in the pullback of the shared point overcategory `N(Aᵒᵖ)_{/a}` along `N(Gᵒᵖ)`. -/
private theorem exists_final_pullback_over_point_of_simplicialUniversalUnit
    {A B : SmallSimplicialCategory.{u}}
    [hKanA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex]
    [hKanB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex]
    (G : B ⟶ A) (a : A) (b_a : B)
    (u_a : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] G.obj b_a))
    (hu : ∀ b : B,
      simplicialGeometricWeakEquivalences
        (G.map b_a b ≫ eHomWhiskerRight SSet.{u}
          (ForgetEnrichment.homOf SSet.{u} u_a) (ForgetEnrichment.of SSet.{u} (G.obj b)))) :
    let OA := NativeCoherentOpposite.O A
    let OB := NativeCoherentOpposite.O B
    let Gop : OB ⟶ OA := NativeCoherentOpposite.opHom G
    let P := pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
        (SSet.const ((vtx OA).symm (op a)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OA)) ((N).map Gop)
    ∃ x₀ : P _⦋0⦌,
      (pullback.snd _ _ : P ⟶ (N).obj OB).app (op ⦋0⦌) x₀ = (vtx OB).symm (op b_a) ∧
        LeanFormalizations.Quasicategories.IsFinal P x₀ := by
  let OA := NativeCoherentOpposite.O A
  let OB := NativeCoherentOpposite.O B
  let Gop : OB ⟶ OA := NativeCoherentOpposite.opHom G
  have hKanOA : ∀ x y : OA, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hKanA y.unop x.unop
  have hKanOB : ∀ x y : OB, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hKanB y.unop x.unop
  let : ((N).obj OA).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} OA) _ _ hKanOA
  let : ((N).obj OB).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} OB) _ _ hKanOB
  let p_y : (Δ[0] : SSet.{u}) ⟶ (N).obj OA := SSet.const ((vtx OA).symm (op a))
  let P := pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p_y) ((N).map Gop)
  let q : P ⟶ (N).obj OB := pullback.snd _ _
  have hqRF : LeanFormalizations.Quasicategories.rightFibrations q :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback _ _)
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  have : InnerFibration q :=
    (SSet.innerFibration_iff q).2
      (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations q hqRF)
  have : P.Quasicategory := SSet.quasicategory_of_innerFibration q
  let b₀ : ((N).obj OB) _⦋0⦌ := (vtx OB).symm (op b_a)
  let b₀' : ((N).obj OA) _⦋0⦌ := ((N).map Gop).app (op ⦋0⦌) b₀
  have hb₀'Eq : b₀' = (vtx OA).symm (op (G.obj b_a)) :=
    nerveMap_vertex_of_object Gop (op b_a)
  let uMap : (op (G.obj b_a) ⟶[SSet.{u}] op a) ⟶
      LeanFormalizations.Quasicategories.rightMappingSpace b₀' ((vtx OA).symm (op a)) :=
    coherentHomToRightMapping (C := OA) (op (G.obj b_a)) (op a) ≫
      (rightMappingSpaceIso _ _).hom ≫ eqToHom (by rw [hb₀'Eq])
  let v₀ : (LeanFormalizations.Quasicategories.rightMappingSpace b₀' ((vtx OA).symm (op a))) _⦋0⦌ :=
    uMap.app (op ⦋0⦌) (SSet.unitHomEquiv _ u_a)
  let w₀ : (LeanFormalizations.Quasicategories.leftJoinExtensions p_y) _⦋0⦌ :=
    (pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p_y)
      (SSet.const b₀')).app (op ⦋0⦌) v₀
  have hw₀Proj : (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p_y).app
      (op ⦋0⦌) w₀ = b₀' := by
    have hCond := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app (pullback.condition
        (f := LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p_y)
        (g := SSet.const b₀')) (op ⦋0⦌)) v₀
    refine hCond.trans ?_
    change ((N).obj OA).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b₀' = b₀'
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext t; fin_cases t; rfl,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  let x₀ : P _⦋0⦌ := SSet.yonedaEquiv
    (pullback.lift (SSet.const w₀) (SSet.const b₀) (by
      rw [SSet.const_comp, SSet.const_comp, hw₀Proj]))
  have hx₀_q : q.app (op ⦋0⦌) x₀ = b₀ := by
    rw [← SSet.yonedaEquiv_comp]
    dsimp only [x₀]
    rw [pullback.lift_snd, SSet.yonedaEquiv_const]
  have hx₀_fst : (pullback.fst _ _ : P ⟶ _).app (op ⦋0⦌) x₀ = w₀ := by
    rw [← SSet.yonedaEquiv_comp]
    dsimp only [x₀]
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  refine ⟨x₀, hx₀_q, (isFinal_iff_rlp_rightFibrationSliceFiberMap q x₀).2 fun d ↦ ?_⟩
  obtain ⟨⟨b⟩, rfl⟩ := (vtx OB).symm.surjective d
  let d' : ((N).obj OA) _⦋0⦌ := ((N).map Gop).app (op ⦋0⦌) ((vtx OB).symm (op b))
  have hd'Eq : d' = (vtx OA).symm (op (G.obj b)) :=
    nerveMap_vertex_of_object Gop (op b)
  let K := LeanFormalizations.Quasicategories.toKanHomotopyCategory.{u}
  let e_u := LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
    b₀' ((vtx OA).symm (op a)) v₀
  let S := pullback
    (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
      (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ P) ≫ q)
    (SSet.const ((vtx OB).symm (op b)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OB)
  let l := rightFibrationSlicePostcompFiberMap q x₀ ((vtx OB).symm (op b))
  let r := rightFibrationSliceFiberMap q x₀ ((vtx OB).symm (op b))
  have hrRF : LeanFormalizations.Quasicategories.rightFibrations r :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (isPullback_vertexFiberMap _ _ _ rfl
        (SSet.const ((vtx OB).symm (op b))))
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : S.KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _
      (LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _) hqRF) _
  have : (pullback q (SSet.const ((vtx OB).symm (op b)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OB)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _ hqRF _
  suffices hIsoR : IsIso (K.map r) by
    exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse r hrRF
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan r).1 hIsoR)
  let pbIso : pullback q (SSet.const ((vtx OB).symm (op b)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OB) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace d' ((vtx OA).symm (op a)) := by
    have hd'Const : (SSet.const ((vtx OB).symm (op b)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OB) ≫
        (N).map Gop = SSet.const d' := SSet.const_comp _ ((N).map Gop)
    refine
      { hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition, pullback.condition_assoc, hd'Const])
        inv := pullback.lift
          (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const ((vtx OB).symm (op b)))
            (by rw [Category.assoc, hd'Const]; exact pullback.condition))
          (pullback.snd _ _) (by rw [pullback.lift_snd])
        hom_inv_id := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp only [Category.id_comp, Category.assoc, pullback.lift_fst]
            · simp only [Category.id_comp, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
                pullback.lift_snd_assoc]
              exact pullback.condition.symm
          · simp only [Category.id_comp, Category.assoc, pullback.lift_snd]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp only [Category.id_comp, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
          · simp only [Category.id_comp, Category.assoc, pullback.lift_snd] }
  let adj0 := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})
  let adj1 := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[1] : SSet.{u})
  let eJ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let aP : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj S ⟶
      Under.mk (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ P) :=
    (adj0.homEquiv S (Under.mk (SSet.const x₀))).symm (pullback.fst _ _)
  let W_P : LeanFormalizations.Quasicategories.simplicialJoin S (Δ[0] : SSet.{u}) ⟶ P := aP.right
  have hWP_inr : LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u}) ≫ W_P =
      SSet.const x₀ := Under.w aP
  have hWP_inl : LeanFormalizations.Quasicategories.simplicialJoinInl S (Δ[0] : SSet.{u}) ≫ W_P =
      pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
          (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ P) ≫ q)
        (SSet.const ((vtx OB).symm (op b))) ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const x₀) := by
    have hProj := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_projection aP
    have hApp : adj0.homEquiv S (Under.mk (SSet.const x₀)) aP = pullback.fst _ _ :=
      (adj0.homEquiv S (Under.mk (SSet.const x₀))).apply_symm_apply _
    rw [hApp] at hProj
    exact hProj.symm
  let fW : LeanFormalizations.Quasicategories.simplicialJoin S (Δ[0] : SSet.{u}) ⟶
      (LeanFormalizations.Quasicategories.leftJoinExtensionsArrow (Δ[0] : SSet.{u}) ⋙
        Arrow.leftFunc).obj (Under.mk p_y) :=
    W_P ≫ pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p_y)
      ((N).map Gop)
  let aOA : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj
      (LeanFormalizations.Quasicategories.simplicialJoin S (Δ[0] : SSet.{u})) ⟶ Under.mk p_y :=
    (adj0.homEquiv _ (Under.mk p_y)).symm fW
  let W_assoc : LeanFormalizations.Quasicategories.simplicialJoin
      (LeanFormalizations.Quasicategories.simplicialJoin S (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶
      (N).obj OA := aOA.right
  have hWassoc_inl : LeanFormalizations.Quasicategories.simplicialJoinInl
      (LeanFormalizations.Quasicategories.simplicialJoin S (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
      W_assoc = W_P ≫ q ≫ (N).map Gop := by
    have hProj := LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_projection aOA
    have hApp : adj0.homEquiv _ (Under.mk p_y) aOA = fW :=
      (adj0.homEquiv _ (Under.mk p_y)).apply_symm_apply _
    rw [hApp] at hProj
    change W_P ≫ pullback.fst _ _ ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p_y = _ at hProj
    rw [pullback.condition] at hProj
    exact hProj.symm
  let W_edge : LeanFormalizations.Quasicategories.simplicialJoin S (Δ[1] : SSet.{u}) ⟶ (N).obj OA :=
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 S ×ₘ eJ.inv) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator S (Δ[0] : SSet.{u}) Δ[0]).inv ≫
      W_assoc
  have hWedge_inr : LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[1] : SSet.{u}) ≫ W_edge =
      SSet.yonedaEquiv.symm e_u.edge := by
    dsimp only [W_edge]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)]
    have hAssocR : LeanFormalizations.Quasicategories.simplicialJoinInr S
          (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator S (Δ[0] : SSet.{u}) Δ[0]).inv =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u}) ×ₘ 𝟙 Δ[0]) := by
      rw [← LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hAssocR]
    have hNat := congrArg Under.Hom.right
      (adj0.homEquiv_naturality_left_symm
        (LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u})) fW)
    have hRHS : ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).map
          (LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u}))).right ≫
        W_assoc =
        ((adj0.homEquiv (Δ[0] : SSet.{u}) (Under.mk p_y)).symm
          (SSet.yonedaEquiv.symm v₀ ≫ pullback.fst _ _)).right := by
      change ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).map
          (LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u})) ≫
          (adj0.homEquiv _ (Under.mk p_y)).symm fW).right = _
      rw [← hNat]
      congr 2
      change (LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u}) ≫ W_P) ≫
          pullback.fst _ _ = _
      rw [hWP_inr, SSet.const_comp, hx₀_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    change eJ.inv ≫ ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).map
        (LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u}))).right ≫
      W_assoc = _
    rw [hRHS]
    have hv := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val
      b₀' ((vtx OA).symm (op a)) v₀
    change eJ.inv ≫ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u})
      b₀' ((vtx OA).symm (op a)) (SSet.yonedaEquiv.symm v₀)).val = _
    rw [hv, Iso.inv_hom_id_assoc]
  have hWedge_inl : LeanFormalizations.Quasicategories.simplicialJoinInl S (Δ[1] : SSet.{u}) ≫ W_edge =
      SSet.const d' := by
    dsimp only [W_edge]
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.id_comp, ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _)]
    have hInl : LeanFormalizations.Quasicategories.simplicialJoinInl S
          (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator S (Δ[0] : SSet.{u}) Δ[0]).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl S (Δ[0] : SSet.{u}) ≫
          LeanFormalizations.Quasicategories.simplicialJoinInl
            (LeanFormalizations.Quasicategories.simplicialJoin S (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) := by
      have h1 : LeanFormalizations.Quasicategories.simplicialJoinInl S (Δ[0] : SSet.{u}) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (𝟙 S ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) =
          LeanFormalizations.Quasicategories.simplicialJoinInl S
            (LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
        rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
      rw [← h1, ← LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator,
        Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hInl, Category.assoc, hWassoc_inl, ← Category.assoc, hWP_inl, Category.assoc,
      ← Category.assoc _ q, pullback.condition_assoc, ← Category.assoc (pullback.snd _ _),
      SSet.comp_const, SSet.const_comp]
  let aEdge : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[1] : SSet.{u})).obj S ⟶
      Under.mk (SSet.yonedaEquiv.symm e_u.edge) := Under.homMk W_edge hWedge_inr
  let toEdge : S ⟶ LeanFormalizations.Quasicategories.rightMappingSpaceOverEdge d' e_u :=
    pullback.lift (adj1.homEquiv S (Under.mk (SSet.yonedaEquiv.symm e_u.edge)) aEdge)
      (pullback.snd _ _)
      (by
        dsimp only [adj1]
        exact (LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_projection aEdge).trans
          (hWedge_inl.trans (SSet.comp_const _ d').symm))
  have hX₀Q : (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ P) ≫ q = SSet.const b₀ := by
    rw [SSet.const_comp, hx₀_q]
  let lEq : S ⟶ LeanFormalizations.Quasicategories.rightMappingSpace ((vtx OB).symm (op b)) b₀ :=
    (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv S ((vtx OB).symm (op b)) b₀).symm
      ⟨W_P ≫ q,
        by rw [← Category.assoc, hWP_inl, Category.assoc, pullback.condition, SSet.comp_const],
        by rw [← Category.assoc, hWP_inr, hX₀Q]⟩
  let lIso : pullback
      (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
        ((SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ P) ≫ q))
      (SSet.const ((vtx OB).symm (op b)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OB) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace ((vtx OB).symm (op b)) b₀ :=
    { hom := pullback.lift
        (pullback.fst _ _ ≫ eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hX₀Q))
        (pullback.snd _ _)
        (by rw [Category.assoc, LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection hX₀Q,
          pullback.condition])
      inv := pullback.lift
        (pullback.fst _ _ ≫ eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hX₀Q.symm))
        (pullback.snd _ _)
        (by rw [Category.assoc, LeanFormalizations.Quasicategories.leftJoinExtensions_transport_projection hX₀Q.symm,
          pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext <;> simp [Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [Category.assoc] }
  have hlEq_eq : lEq = l ≫ lIso.hom := by
    apply pullback.hom_ext
    · have hL : lEq ≫ pullback.fst _ _ =
          adj0.homEquiv S (Under.mk (SSet.const b₀))
            (Under.homMk (W_P ≫ q) (by
              change (LeanFormalizations.Quasicategories.simplicialJoinInr S (Δ[0] : SSet.{u}) ≫ W_P) ≫ q = _
              rw [hWP_inr, hX₀Q]
              rfl)) :=
        pullback.lift_fst _ _ _
      have hR : (l ≫ lIso.hom) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫
            LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp (SSet.const x₀) q ≫
            eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hX₀Q) := by
        dsimp only [l, rightFibrationSlicePostcompFiberMap, lIso,
          LeanFormalizations.Quasicategories.vertexFiberMap]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
      rw [hL, hR]
      have hApp : pullback.fst (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
            (SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ P) ≫ q)
          (SSet.const ((vtx OB).symm (op b))) = adj0.homEquiv S (Under.mk (SSet.const x₀)) aP :=
        ((adj0.homEquiv S (Under.mk (SSet.const x₀))).apply_symm_apply _).symm
      rw [hApp, ← Category.assoc (adj0.homEquiv S (Under.mk (SSet.const x₀)) aP),
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp_homEquiv]
      have hTr : ∀ {q₁ q₂ : (Δ[0] : SSet.{u}) ⟶ (N).obj OB} (hq : q₁ = q₂)
          (u₁ : (LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj S ⟶
            Under.mk q₁),
          adj0.homEquiv S (Under.mk q₁) u₁ ≫
            eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hq) =
          adj0.homEquiv S (Under.mk q₂) (Under.homMk u₁.right ((Under.w u₁).trans hq)) := by
        rintro _ _ rfl u₁
        rw [eqToHom_refl, Category.comp_id]
        apply congrArg (adj0.homEquiv S (Under.mk _))
        apply Under.UnderMorphism.ext
        rfl
      rw [hTr hX₀Q]
      apply congrArg (adj0.homEquiv S (Under.mk (SSet.const b₀)))
      apply Under.UnderMorphism.ext
      rfl
    · exact (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hlEq_iso : IsIso (K.map lEq) := by
    let : (pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
        ((SSet.const x₀ : (Δ[0] : SSet.{u}) ⟶ P) ≫ q))
        (SSet.const ((vtx OB).symm (op b)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OB)).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _) _
    have hl_iso : IsIso (K.map l) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan l).2
        (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms l
          (rlp_rightFibrationSlicePostcompFiberMap q hqRF x₀ ((vtx OB).symm (op b))))
    rw [hlEq_eq, K.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ (K.map l) (K.map lIso.hom) hl_iso (K.mapIso lIso).isIso_hom
  have hToEdge_restrict (w : ((N).obj OA) _⦋0⦌) (i : Fin 2)
      (h : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e_u.edge = SSet.const w) :
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv S d' w
        (toEdge ≫ LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ i) h d')).val =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 S ×ₘ stdSimplex.δ i) ≫
        W_edge := by
    change ((adj0.homEquiv S (Under.mk (SSet.const w))).symm
      ((toEdge ≫ LeanFormalizations.Quasicategories.coneFiberRestrictTo (stdSimplex.δ i) h d') ≫
        pullback.fst _ _)).right = _
    rw [Category.assoc, LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst,
      ← Category.assoc toEdge]
    have hFst : toEdge ≫ pullback.fst _ _ =
        adj1.homEquiv S (Under.mk (SSet.yonedaEquiv.symm e_u.edge)) aEdge :=
      pullback.lift_fst _ _ _
    rw [hFst]
    have hTr : ∀ {q' : (Δ[0] : SSet.{u}) ⟶ (N).obj OA}
        (hq : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e_u.edge = q'),
        ((adj0.homEquiv S (Under.mk q')).symm
          (adj1.homEquiv S (Under.mk (SSet.yonedaEquiv.symm e_u.edge)) aEdge ≫
            LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict (stdSimplex.δ i)
              (SSet.yonedaEquiv.symm e_u.edge) ≫
            eqToHom (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hq))).right =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 S ×ₘ stdSimplex.δ i) ≫
          W_edge := by
      rintro _ rfl
      rw [eqToHom_refl, Category.comp_id, ← Category.assoc]
      have hEq := LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict_homEquiv
        (stdSimplex.δ i) (SSet.yonedaEquiv.symm e_u.edge) aEdge
      rw [hEq, Equiv.symm_apply_apply]
      rfl
    exact hTr h
  have hToEdge_src : toEdge ≫ overEdgeSrc d' e_u =
      lEq ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
        ((vtx OB).symm (op b)) b₀ := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv S d' b₀').injective
    apply Subtype.ext
    rw [hToEdge_restrict, LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
    have hLEqVal : (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv S
        ((vtx OB).symm (op b)) b₀ lEq).val = W_P ≫ q := by
      dsimp only [lEq]
      rw [Equiv.apply_symm_apply]
    rw [hLEqVal, Category.assoc]
    dsimp only [W_edge]
    have hi : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        eJ.hom = stdSimplex.δ (1 : Fin 2) := by
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      congr 1; ext t; fin_cases t; rfl
    have hface : stdSimplex.δ (1 : Fin 2) ≫ eJ.inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      Category.id_comp, hface, ← LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator]
    dsimp only
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hWassoc_inl]
  have hToEdge_tgt : toEdge ≫ overEdgeTgt d' e_u = r ≫ pbIso.hom := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv S d'
      ((vtx OA).symm (op a))).injective
    apply Subtype.ext
    rw [hToEdge_restrict]
    dsimp only [W_edge]
    have hδ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
        stdSimplex.δ (0 : Fin 2) := by
      congr 1; ext t; fin_cases t; rfl
    have hface : stdSimplex.δ (0 : Fin 2) ≫ eJ.inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [← hδ, ← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
      Category.id_comp, hface, ← LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator]
    dsimp only
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
    have hNat := congrArg Under.Hom.right
      (adj0.homEquiv_naturality_left_symm
        (LeanFormalizations.Quasicategories.simplicialJoinInl S (Δ[0] : SSet.{u})) fW)
    change ((LeanFormalizations.Quasicategories.simplicialJoinUnderRight (Δ[0] : SSet.{u})).map
        (LeanFormalizations.Quasicategories.simplicialJoinInl S (Δ[0] : SSet.{u})) ≫
        (adj0.homEquiv _ (Under.mk p_y)).symm fW).right =
      ((adj0.homEquiv S (Under.mk p_y)).symm ((r ≫ pbIso.hom) ≫ pullback.fst _ _)).right
    rw [← hNat]
    congr 2
    change (LeanFormalizations.Quasicategories.simplicialJoinInl S (Δ[0] : SSet.{u}) ≫ W_P) ≫
        pullback.fst _ _ = _
    rw [hWP_inl]
    dsimp only [r, rightFibrationSliceFiberMap, pbIso,
      LeanFormalizations.Quasicategories.vertexFiberMap]
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  -- Combine `rightMappingSpaceOverEdge_cylinderPostcomposition` with `cylinderPostcomposition_coherent`.
  have hTri := congrArg (K.map toEdge ≫ ·) (rightMappingSpaceOverEdge_cylinderPostcomposition d' v₀)
  rw [← K.map_comp, ← K.map_comp, ← Category.assoc toEdge, hToEdge_tgt, Category.assoc r,
    ← Category.assoc toEdge, CartesianMonoidalCategory.comp_lift,
    ← Category.assoc toEdge, hToEdge_src, ← Category.assoc toEdge (SSet.const v₀),
    SSet.comp_const] at hTri
  have hEnr := congrArg (K.map ((ρ_ (op b ⟶[SSet.{u}] op b_a)).inv ≫
      (Gop.map (op b) (op b_a) ⊗ₘ u_a)) ≫ ·)
    (cylinderPostcomposition_coherent (E := OA) (op (G.obj b)) (op (G.obj b_a)) (op a))
  rw [← K.map_comp, ← K.map_comp] at hEnr
  have hOpMapEq : (ρ_ (op b ⟶[SSet.{u}] op b_a)).inv ≫
      (Gop.map (op b) (op b_a) ⊗ₘ u_a) ≫ eComp SSet.{u} (op (G.obj b)) (op (G.obj b_a)) (op a) =
      G.map b_a b ≫ eHomWhiskerRight SSet.{u}
        (ForgetEnrichment.homOf SSet.{u} u_a) (ForgetEnrichment.of SSet.{u} (G.obj b)) := by
    change (ρ_ (b_a ⟶[SSet.{u}] b)).inv ≫
      (G.map b_a b ⊗ₘ u_a) ≫
      (β_ (G.obj b_a ⟶[SSet.{u}] G.obj b) (a ⟶[SSet.{u}] G.obj b_a)).hom ≫
      eComp SSet.{u} a (G.obj b_a) (G.obj b) =
      G.map b_a b ≫ (λ_ (G.obj b_a ⟶[SSet.{u}] G.obj b)).inv ≫
      (u_a ▷ (G.obj b_a ⟶[SSet.{u}] G.obj b)) ≫ eComp SSet.{u} a (G.obj b_a) (G.obj b)
    have hNat : (ρ_ (b_a ⟶[SSet.{u}] b)).inv ≫ (G.map b_a b ⊗ₘ u_a) =
        G.map b_a b ≫ (ρ_ (G.obj b_a ⟶[SSet.{u}] G.obj b)).inv ≫
          ((G.obj b_a ⟶[SSet.{u}] G.obj b) ◁ u_a) := by
      rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc,
        ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    rw [← Category.assoc, hNat, Category.assoc, Category.assoc,
      ← Category.assoc ((G.obj b_a ⟶[SSet.{u}] G.obj b) ◁ u_a),
      braiding_naturality_right,
      ← Category.assoc (ρ_ _).inv, rightUnitor_inv_braiding_assoc, Category.assoc]
  let M_B := (op b ⟶[SSet.{u}] op b_a)
  let h1 : M_B ⟶ LeanFormalizations.Quasicategories.rightMappingSpace ((vtx OB).symm (op b)) b₀ :=
    coherentHomToRightMapping (C := OB) (op b) (op b_a) ≫ (rightMappingSpaceIso _ _).hom
  have hh1_iso : IsIso (K.map h1) := by
    have hG : simplicialGeometricWeakEquivalences (coherentHomToRightMapping (C := OB) (op b) (op b_a)) :=
      coherentHomToRightMapping_weq (C := OB) (op b) (op b_a) (hKanOB _ _)
    have hI : IsIso (K.map (coherentHomToRightMapping (C := OB) (op b) (op b_a))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hG
    dsimp only [h1]
    rw [K.map_comp]
    infer_instance
  have hPostComp_eq :
      h1 ≫ lift (LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
            ((vtx OB).symm (op b)) b₀ ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d' b₀')
          (SSet.const v₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber
            b₀' ((vtx OA).symm (op a))) ≫
        cylinderPostcomposition d' b₀' ((vtx OA).symm (op a)) ≫
        eqToHom (by rw [hd'Eq]) =
      ((ρ_ M_B).inv ≫ (Gop.map (op b) (op b_a) ⊗ₘ u_a)) ≫
        (coherentHomToCylinder (E := OA) (op (G.obj b)) (op (G.obj b_a)) ⊗ₘ
          coherentHomToCylinder (E := OA) (op (G.obj b_a)) (op a)) ≫
        cylinderPostcomposition ((vtx OA).symm (op (G.obj b))) ((vtx OA).symm (op (G.obj b_a)))
          ((vtx OA).symm (op a)) := by
    have hLift1 : h1 ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
          ((vtx OB).symm (op b)) b₀ ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d' b₀' ≫
          eqToHom (by rw [hd'Eq, hb₀'Eq]) =
        Gop.map (op b) (op b_a) ≫
          coherentHomToCylinder (E := OA) (op (G.obj b)) (op (G.obj b_a)) := by
      dsimp only [h1]
      rw [Category.assoc, ← Category.assoc (rightMappingSpaceIso _ _).hom,
        ← rightMappingSpaceIso_naturality, Category.assoc, ← Category.assoc (rightMappingSpaceIso _ _).hom]
      change coherentHomToRightMapping (C := OB) (op b) (op b_a) ≫
        rightMappingSpaceMap ((N).map Gop) ((vtx OB).symm (op b)) b₀ ≫
        rightMappingSpaceCylinderInclusion d' b₀' ≫ eqToHom _ = _
      have hCylNat : rightMappingSpaceCylinderInclusion ((vtx OB).symm (op b)) b₀ ≫
          LeanFormalizations.Quasicategories.cylinderMappingFiberMap ((N).map Gop)
            ((vtx OB).symm (op b)) b₀ =
          rightMappingSpaceMap ((N).map Gop) ((vtx OB).symm (op b)) b₀ ≫
            rightMappingSpaceCylinderInclusion d' b₀' := by
        rw [rightMappingSpaceCylinderInclusion, Category.assoc,
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber_naturality,
          ← Category.assoc, ← rightMappingSpaceIso_naturality, Category.assoc,
          rightMappingSpaceCylinderInclusion]
      rw [← Category.assoc (rightMappingSpaceMap _ _ _), ← hCylNat,
        Category.assoc, ← Category.assoc (coherentHomToRightMapping _ _)]
      exact (coherentHomToCylinder_naturality Gop (op b) (op b_a)).symm
    have hLift2 : SSet.const v₀ ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber b₀'
            ((vtx OA).symm (op a)) ≫ eqToHom (by rw [hb₀'Eq]) =
        (ρ_ M_B).inv ≫ snd M_B (𝟙_ SSet.{u}) ≫ u_a ≫
          coherentHomToCylinder (E := OA) (op (G.obj b_a)) (op a) := by
      have hConst : (SSet.const v₀ : M_B ⟶ _) =
          (ρ_ M_B).inv ≫ snd M_B (𝟙_ SSet.{u}) ≫ u_a ≫ uMap := by
        apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
        have hNat := NatTrans.naturality_apply (u_a ≫ uMap)
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op PUnit.unit
        change (LeanFormalizations.Quasicategories.rightMappingSpace b₀'
            ((vtx OA).symm (op a))).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
            ((u_a ≫ uMap).app (op ⦋0⦌) PUnit.unit) =
          (u_a ≫ uMap).app (op ⦋n⦌) PUnit.unit
        exact hNat.symm
      rw [hConst]
      simp only [Category.assoc]
      congr 3
      dsimp only [uMap, coherentHomToCylinder, rightMappingSpaceCylinderInclusion]
      rw [Category.assoc, Category.assoc]
      congr 2
      have hTrEq : ∀ {z₁ z₂ : ((N).obj OA) _⦋0⦌} (hz : z₁ = z₂),
          (eqToHom (by rw [hz]) :
            LeanFormalizations.Quasicategories.rightMappingSpace z₂ ((vtx OA).symm (op a)) ⟶
              LeanFormalizations.Quasicategories.rightMappingSpace z₁ ((vtx OA).symm (op a))) ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber z₁ ((vtx OA).symm (op a)) ≫
          (eqToHom (by rw [hz]) :
            LeanFormalizations.Quasicategories.cylinderMappingFiber z₁ ((vtx OA).symm (op a)) ⟶
              LeanFormalizations.Quasicategories.cylinderMappingFiber z₂ ((vtx OA).symm (op a))) =
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber z₂ ((vtx OA).symm (op a)) := by
        rintro _ _ rfl; simp
      exact hTrEq hb₀'Eq
    have hTrPost : ∀ {x₁ x₂ y₁ y₂ : ((N).obj OA) _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂),
        (eqToHom (by rw [hx, hy]) ⊗ₘ eqToHom (by rw [hy])) ≫
          cylinderPostcomposition x₂ y₂ ((vtx OA).symm (op a)) =
        cylinderPostcomposition x₁ y₁ ((vtx OA).symm (op a)) ≫ eqToHom (by rw [hx]) := by
      rintro _ _ _ _ rfl rfl; simp
    rw [← hTrPost hd'Eq hb₀'Eq, ← Category.assoc _ (eqToHom _ ⊗ₘ eqToHom _),
      ← Category.assoc h1, ← Category.assoc ((ρ_ M_B).inv ≫ _)]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc]
      rw [hLift1, CartesianMonoidalCategory.tensorHom_fst_assoc,
        CartesianMonoidalCategory.rightUnitor_inv_fst_assoc]
    · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc,
        ← Category.assoc h1 (SSet.const v₀), SSet.comp_const]
      rw [hLift2, CartesianMonoidalCategory.tensorHom_snd_assoc]
  have hRHS_iso : IsIso (K.map (h1 ≫ lift
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
        ((vtx OB).symm (op b)) b₀ ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d' b₀')
      (SSet.const v₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber
        b₀' ((vtx OA).symm (op a))) ≫
      cylinderPostcomposition d' b₀' ((vtx OA).symm (op a)) ≫ eqToHom (by rw [hd'Eq]))) := by
    rw [hPostComp_eq, ← hEnr, ← Category.assoc ((ρ_ M_B).inv ≫ _), Category.assoc (ρ_ M_B).inv,
      hOpMapEq, K.map_comp]
    have hHu_iso : IsIso (K.map (G.map b_a b ≫ eHomWhiskerRight SSet.{u}
        (ForgetEnrichment.homOf SSet.{u} u_a) (ForgetEnrichment.of SSet.{u} (G.obj b)))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hu b)
    have hCoh_iso : IsIso (K.map (coherentHomToCylinder (E := OA) (op (G.obj b)) (op a))) := by
      have h1' : IsIso (K.map (coherentHomToRightMapping (C := OA) (op (G.obj b)) (op a))) :=
        (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
          (coherentHomToRightMapping_weq (C := OA) (op (G.obj b)) (op a) (hKanOA _ _))
      let : (LeanFormalizations.Quasicategories.rightMappingSpace
          ((vtx OA).symm (op (G.obj b))) ((vtx OA).symm (op a))).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      let : (LeanFormalizations.Quasicategories.cylinderMappingFiber
          ((vtx OA).symm (op (G.obj b))) ((vtx OA).symm (op a))).KanComplex :=
        LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
      have h2' : IsIso (K.map (LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber
          ((vtx OA).symm (op (G.obj b))) ((vtx OA).symm (op a)))) :=
        (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
          (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber _ _)
      dsimp only [coherentHomToCylinder, rightMappingSpaceCylinderInclusion]
      rw [K.map_comp, K.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1'
        (@IsIso.comp_isIso _ _ _ _ _ _ _ (K.mapIso (rightMappingSpaceIso _ _)).isIso_hom h2')
    infer_instance
  have hFactor : K.map (r ≫ pbIso.hom ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d'
          ((vtx OA).symm (op a))) =
      K.map lEq ≫ K.map (lift
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
          ((vtx OB).symm (op b)) b₀ ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d' b₀')
        (SSet.const v₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber
          b₀' ((vtx OA).symm (op a))) ≫
        cylinderPostcomposition d' b₀' ((vtx OA).symm (op a))) := by
    rw [← K.map_comp, ← Category.assoc lEq, CartesianMonoidalCategory.comp_lift,
      ← Category.assoc lEq (SSet.const v₀), SSet.comp_const]
    exact hTri
  have hLiftIso : IsIso (K.map (lift
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
        ((vtx OB).symm (op b)) b₀ ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d' b₀')
      (SSet.const v₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber
        b₀' ((vtx OA).symm (op a))) ≫
      cylinderPostcomposition d' b₀' ((vtx OA).symm (op a)))) := by
    have hMid : IsIso (K.map (lift
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
          ((vtx OB).symm (op b)) b₀ ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d' b₀')
        (SSet.const v₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber
          b₀' ((vtx OA).symm (op a))) ≫
        cylinderPostcomposition d' b₀' ((vtx OA).symm (op a))) ≫
        K.map (eqToHom (by rw [hd'Eq]))) := by
      rw [← K.map_comp]
      have : IsIso (K.map h1 ≫ K.map ((lift
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap ((N).map Gop)
            ((vtx OB).symm (op b)) b₀ ≫
            LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d' b₀')
          (SSet.const v₀ ≫ LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber
            b₀' ((vtx OA).symm (op a))) ≫
          cylinderPostcomposition d' b₀' ((vtx OA).symm (op a))) ≫ eqToHom (by rw [hd'Eq]))) := by
        rw [← K.map_comp, Category.assoc, Category.assoc]
        exact hRHS_iso
      exact IsIso.of_isIso_comp_left (K.map h1) _
    have : IsIso (K.map (eqToHom (by rw [hd'Eq]) :
        LeanFormalizations.Quasicategories.cylinderMappingFiber d' ((vtx OA).symm (op a)) ⟶ _)) :=
      K.map_isIso _
    exact IsIso.of_isIso_comp_right _ (K.map (eqToHom (by rw [hd'Eq])))
  have hCompIso : IsIso (K.map r ≫ K.map (pbIso.hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d'
        ((vtx OA).symm (op a)))) := by
    rw [← K.map_comp, hFactor]
    exact @IsIso.comp_isIso _ _ _ _ _ (K.map lEq) _ hlEq_iso hLiftIso
  have hToCylIso : IsIso (K.map (pbIso.hom ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d'
        ((vtx OA).symm (op a)))) := by
    rw [K.map_comp]
    let : (LeanFormalizations.Quasicategories.rightMappingSpace d' ((vtx OA).symm (op a))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.cylinderMappingFiber d' ((vtx OA).symm (op a))).KanComplex :=
      LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
    have h2 : IsIso (K.map (LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber d'
        ((vtx OA).symm (op a)))) :=
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber _ _)
    exact @IsIso.comp_isIso _ _ _ _ _ (K.map pbIso.hom) _ (K.mapIso pbIso).isIso_hom h2
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (K.map r) _ hToCylIso hCompIso

/-- **Objectwise formula for left adjoints to simplicial nerves.**
If `L : N(A) ⟶ N(B)` is left adjoint to `N(G) : N(B) ⟶ N(A)` and an object `a : A` admits an
object `b_a : B` and a unit point `u_a : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] G.obj b_a)` whose enriched
precomposition map `G.map b_a b ≫ eHomWhiskerRight SSet.{u} (homOf u_a) (of (G.obj b))` is a
simplicial geometric weak equivalence for every `b : B`, then `L` carries `(vtx A).symm a` to a
vertex isomorphic in `N(B).HomotopyCategory` to `(vtx B).symm b_a`. -/
theorem quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit
    {A B : SmallSimplicialCategory.{u}}
    [hKanA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex]
    [hKanB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex]
    {G : B ⟶ A} {L : (N).obj A ⟶ (N).obj B}
    (hL : IsQuasicategoryLeftAdjoint L ((N).map G))
    (a : A) (b_a : B)
    (u_a : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] G.obj b_a))
    (hu : ∀ b : B,
      simplicialGeometricWeakEquivalences
        (G.map b_a b ≫ eHomWhiskerRight SSet.{u}
          (ForgetEnrichment.homOf SSet.{u} u_a) (ForgetEnrichment.of SSet.{u} (G.obj b)))) :
    Nonempty
      (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) ((vtx A).symm a)) ≅
        SSet.HomotopyCategory.mk ((vtx B).symm b_a)) := by
  open LeanFormalizations.Quasicategories.SimplicialComponents in
  let FA := ForgetEnrichment SSet.{u} A
  let FB := ForgetEnrichment SSet.{u} B
  let : ((N).obj A).Quasicategory :=
    @SimplicialNerve.quasicategory FA _ _ hKanA
  let : ((N).obj B).Quasicategory :=
    @SimplicialNerve.quasicategory FB _ _ hKanB
  let PA := nerveHomotopyCategoryToComponents FA
  let PB := nerveHomotopyCategoryToComponents FB
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  have hVtxEq : ∀ (C : SmallSimplicialCategory.{u}) (c : C),
      (vtx C).symm c = simplicialNerveVertex (ForgetEnrichment.of SSet.{u} c) := by
    intro C c
    apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} C)).injective
    rw [simplicialNerveVertex, Equiv.apply_symm_apply]
    change ForgetEnrichment.of SSet.{u}
        (((vtx C).symm c).obj (SimplicialThickening.mk (ULift.up 0))) =
      ForgetEnrichment.of SSet.{u} c
    rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
  have hEdgeNat : ∀ (b₁ b₂ : B)
      (f : ForgetEnrichment.of SSet.{u} b₁ ⟶ ForgetEnrichment.of SSet.{u} b₂),
      PA.map ((SSet.mapHomotopyCategory ((N).map G)).map
          (SSet.HomotopyCategory.homMk (simplicialNerveEdge f))) =
        (componentFunctor G).map
          (PB.map (SSet.HomotopyCategory.homMk (simplicialNerveEdge f))) := by
    intro b₁ b₂ f
    let X : FB := ForgetEnrichment.of SSet.{u} b₁
    let Y : FB := ForgetEnrichment.of SSet.{u} b₂
    let X' : FA := ForgetEnrichment.of SSet.{u} (G.obj b₁)
    let Y' : FA := ForgetEnrichment.of SSet.{u} (G.obj b₂)
    let f' : X' ⟶ Y' := ForgetEnrichment.homOf SSet.{u}
      (ForgetEnrichment.homTo SSet.{u} f ≫ G.map b₁ b₂)
    have hvX : ((N).map G).app (op ⦋0⦌) (simplicialNerveVertex X) = simplicialNerveVertex X' := by
      rw [← hVtxEq B b₁, ← hVtxEq A (G.obj b₁)]
      exact nerveMap_vertex_of_object G b₁
    have hvY : ((N).map G).app (op ⦋0⦌) (simplicialNerveVertex Y) = simplicialNerveVertex Y' := by
      rw [← hVtxEq B b₂, ← hVtxEq A (G.obj b₂)]
      exact nerveMap_vertex_of_object G b₂
    have hEdgeEq : ((simplicialNerveEdge f).map ((N).map G)).edge =
        (simplicialNerveEdge f').edge := by
      change (((ordinaryToSimplicialNerve FB).app (op ⦋1⦌) (ComposableArrows.mk₁ f)).comp
          SSet.{u} G) =
        (ordinaryToSimplicialNerve FA).app (op ⦋1⦌) (ComposableArrows.mk₁ f')
      rw [ordinaryToSimplicialNerve_app, ordinaryToSimplicialNerve_app]
      have ho : ∀ i : SimplicialThickening (ULift.{u} (Fin 2)),
          (((ordinaryChainSimplex (ComposableArrows.mk₁ f)).comp SSet.{u} G).obj i : A) =
            ((ordinaryChainSimplex (ComposableArrows.mk₁ f')).obj i : A) := by
        rintro ⟨⟨i⟩⟩
        change G.obj ((ordinaryChainSimplex (ComposableArrows.mk₁ f)).obj ⟨⟨i⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ f')).obj ⟨⟨i⟩⟩
        rw [ordinaryChainSimplex_obj, ordinaryChainSimplex_obj]
        fin_cases i <;> rfl
      refine EnrichedFunctor.ext SSet.{u} ho fun i j ↦ ?_
      rcases i with ⟨⟨i⟩⟩
      rcases j with ⟨⟨j⟩⟩
      fin_cases i <;> fin_cases j
      · have h0 : (ordinaryChainSimplex (ComposableArrows.mk₁ f)).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫
            G.map ((ordinaryChainSimplex (ComposableArrows.mk₁ f)).obj ⟨⟨0⟩⟩)
              ((ordinaryChainSimplex (ComposableArrows.mk₁ f)).obj ⟨⟨0⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ f')).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ := by
          rw [ordinaryChainSimplex_map _ _ _ (by decide), ordinaryChainSimplex_map _ _ _ (by decide)]
          have hId1 : (ComposableArrows.mk₁ f).map (homOfLE (le_refl (0 : Fin 2))) = 𝟙 X :=
            ComposableArrows.map'_self _ 0
          have hId2 : (ComposableArrows.mk₁ f').map (homOfLE (le_refl (0 : Fin 2))) = 𝟙 X' :=
            ComposableArrows.map'_self _ 0
          rw [hId1, hId2, Category.assoc]
          exact congrArg (_ ≫ ·) (G.map_id b₁)
        exact (Category.comp_id _).trans (h0.trans (Category.id_comp _).symm)
      · have h01 : (ordinaryChainSimplex (ComposableArrows.mk₁ f)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
            G.map ((ordinaryChainSimplex (ComposableArrows.mk₁ f)).obj ⟨⟨0⟩⟩)
              ((ordinaryChainSimplex (ComposableArrows.mk₁ f)).obj ⟨⟨1⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ f')).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
          rw [ordinaryChainSimplex_map _ _ _ (by decide), ordinaryChainSimplex_map _ _ _ (by decide)]
          have hM1 : (ComposableArrows.mk₁ f).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f := by
            simp [ComposableArrows.mk₁]
          have hM2 : (ComposableArrows.mk₁ f').map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f' := by
            simp [ComposableArrows.mk₁]
          rw [hM1, hM2, Category.assoc]
          rfl
        exact (Category.comp_id _).trans (h01.trans (Category.id_comp _).symm)
      · exact (simplicialThickening_isInitial_of_lt _ _
          (show ULift.up (0 : Fin 2) < ULift.up 1 by decide)).hom_ext _ _
      · have h1 : (ordinaryChainSimplex (ComposableArrows.mk₁ f)).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ ≫
            G.map ((ordinaryChainSimplex (ComposableArrows.mk₁ f)).obj ⟨⟨1⟩⟩)
              ((ordinaryChainSimplex (ComposableArrows.mk₁ f)).obj ⟨⟨1⟩⟩) =
          (ordinaryChainSimplex (ComposableArrows.mk₁ f')).map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ := by
          rw [ordinaryChainSimplex_map _ _ _ (by decide), ordinaryChainSimplex_map _ _ _ (by decide)]
          have hId1 : (ComposableArrows.mk₁ f).map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 Y :=
            ComposableArrows.map'_self _ 1
          have hId2 : (ComposableArrows.mk₁ f').map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 Y' :=
            ComposableArrows.map'_self _ 1
          rw [hId1, hId2, Category.assoc]
          exact congrArg (_ ≫ ·) (G.map_id b₂)
        exact (Category.comp_id _).trans (h1.trans (Category.id_comp _).symm)
    have hHomMkPA : ∀ {u₁ u₂ : ((N).obj A) _⦋0⦌} (e₁ : Edge u₁ u₂)
        (e₂ : Edge (simplicialNerveVertex X') (simplicialNerveVertex Y'))
        (hu₁ : u₁ = simplicialNerveVertex X') (hu₂ : u₂ = simplicialNerveVertex Y')
        (he : e₁.edge = e₂.edge),
        HEq (PA.map (SSet.HomotopyCategory.homMk e₁))
          (PA.map (SSet.HomotopyCategory.homMk e₂)) := by
      rintro _ _ e₁ e₂ rfl rfl he
      rw [Edge.ext he]
    refine (congrArg PA.map (SSet.mapHomotopyCategory_map_homMk ((N).map G)
      (simplicialNerveEdge f))).trans ?_
    refine (eq_of_heq (hHomMkPA ((simplicialNerveEdge f).map ((N).map G))
      (simplicialNerveEdge f') hvX hvY hEdgeEq)).trans ?_
    exact (nerveHomotopyCategoryToComponents_map_edge f').trans
      (congrArg (componentFunctor G).map (nerveHomotopyCategoryToComponents_map_edge f)).symm
  let u₀ : (a ⟶[SSet.{u}] G.obj b_a) _⦋0⦌ := SSet.unitHomEquiv _ u_a
  let η_c : of.{u} (ForgetEnrichment.of SSet.{u} a) ⟶
      of.{u} (ForgetEnrichment.of SSet.{u} (G.obj b_a)) := homMk u₀
  have hBijComp : ∀ b : B, Function.Bijective
      (fun g' : of.{u} (ForgetEnrichment.of SSet.{u} b_a) ⟶
          of.{u} (ForgetEnrichment.of SSet.{u} b) ↦
        η_c ≫ (componentFunctor G).map g') := by
    intro b
    let m_b := G.map b_a b ≫ eHomWhiskerRight SSet.{u}
      (ForgetEnrichment.homOf SSet.{u} u_a) (ForgetEnrichment.of SSet.{u} (G.obj b))
    let : IsIso (Q.map m_b) := Localization.inverts Q simplicialGeometricWeakEquivalences m_b (hu b)
    let eLeft := SimplicialFunctor.localizedHomEquiv Q
      (ForgetEnrichment.of SSet.{u} b_a) (ForgetEnrichment.of SSet.{u} b)
    let eRight := SimplicialFunctor.localizedHomEquiv Q
      (ForgetEnrichment.of SSet.{u} a) (ForgetEnrichment.of SSet.{u} (G.obj b))
    let ePost : (Q.obj Δ[0] ⟶ Q.obj (b_a ⟶[SSet.{u}] b)) ≃
        (Q.obj Δ[0] ⟶ Q.obj (a ⟶[SSet.{u}] G.obj b)) :=
      (Iso.refl (Q.obj Δ[0])).homCongr (asIso (Q.map m_b))
    have hComm : (fun g' ↦ η_c ≫ (componentFunctor G).map g') =
        eRight.symm ∘ ePost ∘ eLeft := by
      funext g'
      apply eRight.injective
      change eRight (η_c ≫ (componentFunctor G).map g') =
        eRight (eRight.symm ((Iso.refl (Q.obj Δ[0])).inv ≫ eLeft g' ≫ Q.map m_b))
      rw [Equiv.apply_symm_apply, Iso.refl_inv, Category.id_comp]
      obtain ⟨v, rfl⟩ := homMk_surjective (ForgetEnrichment.of SSet.{u} b_a)
        (ForgetEnrichment.of SSet.{u} b) g'
      change eRight (homMk u₀ ≫ homMk ((G.map b_a b).app (op ⦋0⦌) v)) =
        eLeft (homMk v) ≫ Q.map m_b
      rw [homMk_comp, SimplicialFunctor.localizedHomEquiv_homMk,
        SimplicialFunctor.localizedHomEquiv_homMk, ← Q.map_comp]
      congr 1
      exact (SSet.yonedaEquiv_symm_comp v m_b).symm
    exact hComm ▸ (eLeft.trans (ePost.trans eRight.symm)).bijective
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  let x_a : ((N).obj A).HomotopyCategory := SSet.HomotopyCategory.mk ((vtx A).symm a)
  let L_a : ((N).obj B).HomotopyCategory := (SSet.mapHomotopyCategory L).obj x_a
  let B_a : ((N).obj B).HomotopyCategory := SSet.HomotopyCategory.mk ((vtx B).symm b_a)
  have hx_a_obj : PA.obj x_a = of.{u} (ForgetEnrichment.of SSet.{u} a) := by
    dsimp only [x_a]
    rw [hVtxEq A a, nerveHomotopyCategoryToComponents_obj, simplicialNerveVertex,
      Equiv.apply_symm_apply]
  have hB_a_obj : PB.obj B_a = of.{u} (ForgetEnrichment.of SSet.{u} b_a) := by
    dsimp only [B_a]
    rw [hVtxEq B b_a, nerveHomotopyCategoryToComponents_obj, simplicialNerveVertex,
      Equiv.apply_symm_apply]
  have hGB_a_obj : PA.obj ((SSet.mapHomotopyCategory ((N).map G)).obj B_a) =
      of.{u} (ForgetEnrichment.of SSet.{u} (G.obj b_a)) :=
    congrArg (componentFunctor G).obj hB_a_obj
  let η₀ : x_a ⟶ (SSet.mapHomotopyCategory ((N).map G)).obj B_a :=
    PA.preimage (eqToHom hx_a_obj ≫ η_c ≫ eqToHom hGB_a_obj.symm)
  have hPA_η₀ : PA.map η₀ = eqToHom hx_a_obj ≫ η_c ≫ eqToHom hGB_a_obj.symm :=
    PA.map_preimage _
  have hBijHo : ∀ Y : ((N).obj B).HomotopyCategory,
      Function.Bijective (fun g : B_a ⟶ Y ↦
        η₀ ≫ (SSet.mapHomotopyCategory ((N).map G)).map g) := by
    intro Y
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      let b : B := vtx B y
      have hyEq : y = simplicialNerveVertex (ForgetEnrichment.of SSet.{u} b) := by
        dsimp only [b]
        rw [← hVtxEq B (vtx B y), Equiv.symm_apply_apply]
      let Y := SSet.HomotopyCategory.mk y
      have hB_a_mk : B_a = SSet.HomotopyCategory.mk
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} b_a)) :=
        congrArg SSet.HomotopyCategory.mk (hVtxEq B b_a)
      have hY_mk : Y = SSet.HomotopyCategory.mk
          (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} b)) :=
        congrArg SSet.HomotopyCategory.mk hyEq
      have hY_obj : PB.obj Y = of.{u} (ForgetEnrichment.of SSet.{u} b) := by
        rw [hY_mk, nerveHomotopyCategoryToComponents_obj, simplicialNerveVertex,
          Equiv.apply_symm_apply]
      have hGY_obj : PA.obj ((SSet.mapHomotopyCategory ((N).map G)).obj Y) =
          of.{u} (ForgetEnrichment.of SSet.{u} (G.obj b)) :=
        congrArg (componentFunctor G).obj hY_obj
      have hNatMap : ∀ g : B_a ⟶ Y,
          PA.map ((SSet.mapHomotopyCategory ((N).map G)).map g) =
            (componentFunctor G).map (PB.map g) := by
        intro g
        obtain ⟨f, hf⟩ := homMk_simplicialNerveEdge_surjective
          (ForgetEnrichment.of SSet.{u} b_a) (ForgetEnrichment.of SSet.{u} b)
          (eqToHom hB_a_mk.symm ≫ g ≫ eqToHom hY_mk)
        have hgEq : g = eqToHom hB_a_mk ≫
            SSet.HomotopyCategory.homMk (simplicialNerveEdge f) ≫ eqToHom hY_mk.symm := by
          have h1 := congrArg (fun k ↦ eqToHom hB_a_mk ≫ k ≫ eqToHom hY_mk.symm) hf.symm
          dsimp only at h1
          exact (by simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id] : g =
              eqToHom hB_a_mk ≫ (eqToHom hB_a_mk.symm ≫ g ≫ eqToHom hY_mk) ≫
                eqToHom hY_mk.symm).trans h1
        have hEqMap : ∀ {U V : ((N).obj B).HomotopyCategory} (h : U = V),
            PA.map ((SSet.mapHomotopyCategory ((N).map G)).map (eqToHom h)) =
              (componentFunctor G).map (PB.map (eqToHom h)) := by
          rintro U _ rfl
          induction U using SSet.HomotopyCategory.rec with
          | mk u =>
            simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
            rfl
        rw [hgEq, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
          hEqMap, hEqMap, hEdgeNat,
          ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      have hFactor : ∀ g : B_a ⟶ Y,
          PA.map (η₀ ≫ (SSet.mapHomotopyCategory ((N).map G)).map g) =
            eqToHom hx_a_obj ≫
              (η_c ≫ (componentFunctor G).map
                (eqToHom hB_a_obj.symm ≫ PB.map g ≫ eqToHom hY_obj)) ≫
              eqToHom hGY_obj.symm := by
        intro g
        rw [Functor.map_comp, hPA_η₀, hNatMap, Functor.map_comp, Functor.map_comp]
        have hEqG : ∀ {u v : ComponentCategory.{u} FB} (h : u = v),
            (componentFunctor G).map (eqToHom h) = eqToHom (congrArg (componentFunctor G).obj h) := by
          rintro _ _ rfl; simp
        rw [hEqG hB_a_obj.symm, hEqG hY_obj]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      constructor
      · intro g₁ g₂ hEq
        have h1 := (hFactor g₁).symm.trans ((congrArg PA.map hEq).trans (hFactor g₂))
        have h1' := (cancel_epi (eqToHom hx_a_obj)).1 h1
        have h2 := (cancel_mono (eqToHom hGY_obj.symm)).1 h1'
        have h3 := (hBijComp b).1 h2
        have h3' := (cancel_epi (eqToHom hB_a_obj.symm)).1 h3
        have h4 := (cancel_mono (eqToHom hY_obj)).1 h3'
        exact PB.map_injective h4
      · intro f
        obtain ⟨g', hg'⟩ := (hBijComp b).2
          (eqToHom hx_a_obj.symm ≫ PA.map f ≫ eqToHom hGY_obj)
        let g : B_a ⟶ Y := PB.preimage (eqToHom hB_a_obj ≫ g' ≫ eqToHom hY_obj.symm)
        refine ⟨g, PA.map_injective ?_⟩
        rw [hFactor g, PB.map_preimage]
        have hMid : eqToHom hB_a_obj.symm ≫ (eqToHom hB_a_obj ≫ g' ≫ eqToHom hY_obj.symm) ≫
            eqToHom hY_obj = g' := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]
        rw [hMid]
        have hg'' : η_c ≫ (componentFunctor G).map g' =
            eqToHom hx_a_obj.symm ≫ PA.map f ≫ eqToHom hGY_obj := hg'
        refine (congrArg (fun k ↦ eqToHom hx_a_obj ≫ k ≫ eqToHom hGY_obj.symm) hg'').trans ?_
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
  let α : L_a ⟶ B_a := (adj.homEquiv x_a B_a).symm η₀
  have hα : adj.unit.app x_a ≫ (SSet.mapHomotopyCategory ((N).map G)).map α = η₀ := by
    dsimp only [α]
    rw [Adjunction.homEquiv_counit]
    have hEq := (adj.homEquiv x_a B_a).apply_symm_apply η₀
    rw [Adjunction.homEquiv_unit] at hEq
    exact hEq
  obtain ⟨β, hβ⟩ := (hBijHo L_a).2 (adj.unit.app x_a)
  dsimp only at hβ
  have hαβ : α ≫ β = 𝟙 L_a := by
    apply (adj.homEquiv x_a L_a).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      hα, hβ, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hβα : β ≫ α = 𝟙 B_a := by
    apply (hBijHo B_a).1
    dsimp only
    rw [Functor.map_comp, ← Category.assoc, hβ, hα, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  exact ⟨{ hom := α, inv := β, hom_inv_id := hαβ, inv_hom_id := hβα }⟩

/-- **Kan-enriched simplicial-nerve left-adjoint criterion.**
Let `G : B ⟶ A` be a simplicial functor between locally Kan simplicial categories. If every object
`a : A` admits an object `F₀ a : B` and a unit point
`u a : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] G.obj (F₀ a))` whose enriched precomposition map
`G.map (F₀ a) b ≫ eHomWhiskerRight SSet.{u} (homOf (u a)) (of (G.obj b))` is a simplicial geometric
weak equivalence for every `b : B`, then `N(G) : N(B) ⟶ N(A)` admits a left adjoint
`L : N(A) ⟶ N(B)` carrying each `(vtx A).symm a` to a vertex isomorphic in
`N(B).HomotopyCategory` to `(vtx B).symm (F₀ a)`. -/
theorem exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
    {A B : SmallSimplicialCategory.{u}}
    [hKanA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex]
    [hKanB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex]
    (G : B ⟶ A) (F₀ : A → B)
    (u : ∀ a : A, 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] G.obj (F₀ a)))
    (hu : ∀ (a : A) (b : B),
      simplicialGeometricWeakEquivalences
        (G.map (F₀ a) b ≫ eHomWhiskerRight SSet.{u}
          (ForgetEnrichment.homOf SSet.{u} (u a)) (ForgetEnrichment.of SSet.{u} (G.obj b)))) :
    ∃ L : (N).obj A ⟶ (N).obj B,
      IsQuasicategoryLeftAdjoint L ((N).map G) ∧
      ∀ a : A, Nonempty
        (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) ((vtx A).symm a)) ≅
          SSet.HomotopyCategory.mk ((vtx B).symm (F₀ a))) := by
  let OA := NativeCoherentOpposite.O A
  let OB := NativeCoherentOpposite.O B
  let Gop : OB ⟶ OA := NativeCoherentOpposite.opHom G
  have hKanOA : ∀ x y : OA, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hKanA y.unop x.unop
  have hKanOB : ∀ x y : OB, (x ⟶[SSet.{u}] y).KanComplex := fun x y ↦ hKanB y.unop x.unop
  let : ((N).obj A).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} A) _ _ hKanA
  let : ((N).obj B).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} B) _ _ hKanB
  let : ((N).obj OA).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} OA) _ _ hKanOA
  let : ((N).obj OB).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} OB) _ _ hKanOB
  -- First prove `(N).map Gop : N(OB) ⟶ N(OA)` has a right adjoint via HTT Proposition 5.2.4.2.
  have hRight : ∃ R' : (N).obj OA ⟶ (N).obj OB, IsQuasicategoryLeftAdjoint ((N).map Gop) R' := by
    rw [exists_rightAdjoint_iff_pullback_preservesRepresentability,
      preservesRepresentableRightFibrations_iff_pointOvercategories]
    intro y
    obtain ⟨⟨a⟩, rfl⟩ := (vtx OA).symm.surjective y
    let eOv := simplicialOvercategoryIsoShared
      (SSet.const ((vtx OA).symm (op a)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OA)
    let P := pullback (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection
        (SSet.const ((vtx OA).symm (op a)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OA)) ((N).map Gop)
    have hPbIso : pullback (simplicialOvercategoryProjection
        (SSet.const ((vtx OA).symm (op a)) : (Δ[0] : SSet.{u}) ⟶ (N).obj OA)) ((N).map Gop) ≅ P := by
      refine
        { hom := pullback.lift (pullback.fst _ _ ≫ eOv.hom) (pullback.snd _ _)
            (by rw [Category.assoc, simplicialOvercategoryIsoShared_projection, pullback.condition])
          inv := pullback.lift (pullback.fst _ _ ≫ eOv.inv) (pullback.snd _ _)
            (by rw [Category.assoc, ← simplicialOvercategoryIsoShared_projection,
              Iso.inv_hom_id_assoc, pullback.condition])
          hom_inv_id := by
            apply pullback.hom_ext <;> simp [Category.assoc]
          inv_hom_id := by
            apply pullback.hom_ext <;> simp [Category.assoc] }
    refine ⟨(isRightFibration_iff_rightFibrations _).2
      (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _))), ?_⟩
    obtain ⟨x₀, _, hx₀⟩ := exists_final_pullback_over_point_of_simplicialUniversalUnit
      G a (F₀ a) (u a) (hu a)
    exact ⟨hPbIso.inv.app (op ⦋0⦌) x₀, hx₀.map_iso hPbIso.symm⟩
  obtain ⟨R', hR'⟩ := hRight
  have hOp : IsQuasicategoryLeftAdjoint (SSet.opFunctor.map R')
      (SSet.opFunctor.map ((N).map Gop)) := hR'.op
  let eA := nerveOppositeIso A
  let eB := nerveOppositeIso B
  let opOpA := (SSet.opFunctorCompOpFunctorIso.app ((N).obj A)).symm
  let opOpB := (SSet.opFunctorCompOpFunctorIso.app ((N).obj B)).symm
  let aIso : (N).obj A ≅ ((N).obj OA).op := opOpA ≪≫ SSet.opFunctor.mapIso eA
  let bIso : (N).obj B ≅ ((N).obj OB).op := opOpB ≪≫ SSet.opFunctor.mapIso eB
  let : ((N).obj OA).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : ((N).obj OB).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hL : IsQuasicategoryLeftAdjoint (aIso.hom ≫ SSet.opFunctor.map R' ≫ bIso.inv) ((N).map G) :=
    hOp.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso aIso.hom)
      (categoricalEquivalences.of_isIso bIso.hom)
      (by
        rw [Category.assoc, Category.assoc, bIso.inv_hom_id, Category.comp_id]
        exact AreHomotopic.refl _)
      (by
        have hSq : (N).map G ≫ aIso.hom = bIso.hom ≫ SSet.opFunctor.map ((N).map Gop) := by
          dsimp only [aIso, bIso, Iso.trans_hom, opOpA, opOpB, Iso.symm_hom, Functor.mapIso_hom]
          rw [← Category.assoc]
          have hNatOp : (N).map G ≫ (SSet.opFunctorCompOpFunctorIso.app ((N).obj A)).inv =
              (SSet.opFunctorCompOpFunctorIso.app ((N).obj B)).inv ≫
                SSet.opFunctor.map (SSet.opFunctor.map ((N).map G)) :=
            SSet.opFunctorCompOpFunctorIso.inv.naturality ((N).map G)
          rw [hNatOp, Category.assoc, ← SSet.opFunctor.map_comp,
            nerveOppositeIso_naturality G, SSet.opFunctor.map_comp, Category.assoc]
        rw [hSq]
        exact AreHomotopic.refl _)
  exact ⟨aIso.hom ≫ SSet.opFunctor.map R' ≫ bIso.inv, hL, fun a ↦
    quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit hL a (F₀ a) (u a) (hu a)⟩

/-! ### Section 2: The `∞`-categories `Cat_∞^{𝒦}` and inclusions `Cat_∞^{𝒦'} ⟶ Cat_∞^{𝒦}` -/

/-- The type of small quasicategories (in `SSet.{u}`) admitting all `𝒦`-indexed colimits. -/
@[expose]
def ColimitQuasicategory (𝒦 : ObjectProperty SSet.{u}) : Type (u + 1) :=
  { C : SmallQuasicategory.{u} // AdmitsColimitsIndexedBy 𝒦 C.1 }

/-- The full subcomplex of the Hom Kan complex `(C.1 ⟶[SSet.{u + 1}] D.1)` in
`catInfinitySimplicial` spanned by `𝒦`-colimit-preserving functors. -/
@[expose]
def colimitPreservingHom (𝒦 : ObjectProperty SSet.{u})
    (C D : SmallQuasicategory.{u}) : (C ⟶[SSet.{u + 1}] D).Subcomplex :=
  fullSubcategory (C ⟶[SSet.{u + 1}] D) fun x ↦
    PreservesColimitsIndexedBy 𝒦 (catInfinity.homVertexEquiv C D (HomotopyCategory.objEquiv x))

/-- Vertices of `colimitPreservingHom 𝒦 C D` are exactly the `𝒦`-colimit-preserving functors. -/
theorem mem_colimitPreservingHom_zero (𝒦 : ObjectProperty SSet.{u})
    (C D : SmallQuasicategory.{u}) (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    v ∈ (colimitPreservingHom 𝒦 C D).obj (op ⦋0⦌) ↔
      PreservesColimitsIndexedBy 𝒦 (catInfinity.homVertexEquiv C D v) := by
  rw [colimitPreservingHom, mem_fullSubcategory_obj_zero]
  rfl

private theorem homIsoULiftEquivalenceCore_vertex {C D : SmallQuasicategory.{u}}
    (t : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    (ULift.down ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) t)).val =
      functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D t) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have hComp := catInfinity.homIsoULiftEquivalenceCore_hom_comp C D
  have hApp := ConcreteCategory.congr_hom (CC := fun T : Type (u + 1) ↦ T)
    (NatTrans.congr_app hComp (op ⦋0⦌)) t
  have hInc := catInfinity.homInclusion_app_vertex t
  have hEq : (simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋0⦌)
      (ULift.up (ULift.down ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) t)).val) =
      SSet.unitHomEquiv _ (curry' (L.map (catInfinity.homVertexEquiv C D t))) := hApp.trans hInc
  have hExp : (simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D t))) =
      SSet.unitHomEquiv _ (curry' (L.map (catInfinity.homVertexEquiv C D t))) := by
    let f := catInfinity.homVertexEquiv C D t
    let x₀ : (L.obj ((ihom C.1).obj D.1)) _⦋0⦌ := ULift.up (functionSpaceVertexEquiv C.1 D.1 f)
    have hUnit : (SSet.unitHomEquiv _).symm
        ((simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋0⦌) x₀) =
        (SSet.unitHomEquiv _).symm x₀ ≫ simplicialULiftExpComparison.{u, u + 1} C.1 D.1 := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change _ = (simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋0⦌)
        (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm x₀))
      rw [Equiv.apply_symm_apply]
    apply (SSet.unitHomEquiv _).symm.injective
    rw [Equiv.symm_apply_apply, hUnit]
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, show MonoidalClosed.uncurry (simplicialULiftExpComparison.{u, u + 1} C.1 D.1) = _ from
      MonoidalClosed.uncurry_curry _]
    have hLiftPt : (SSet.unitHomEquiv (L.obj ((ihom C.1).obj D.1))).symm x₀ =
        Functor.LaxMonoidal.ε L ≫ L.map (curry' f) := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hLiftPt, MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← L.map_comp, ← MonoidalClosed.uncurry_eq]
    have hU : MonoidalClosed.uncurry (curry' f) = (ρ_ C.1).hom ≫ f := by
      rw [curry', MonoidalClosed.uncurry_curry]
    have hU' : MonoidalClosed.uncurry (curry' (L.map f)) = (ρ_ (L.obj C.1)).hom ≫ L.map f := by
      rw [curry', MonoidalClosed.uncurry_curry]
    rw [hU, hU', L.map_comp, ← Category.assoc (L.obj C.1 ◁ Functor.LaxMonoidal.ε L),
      ← Category.assoc _ (L.map (ρ_ C.1).hom)]
    congr 1
    exact (Functor.LaxMonoidal.right_unitality L C.1).symm
  have hMono : Function.Injective ((simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋0⦌)) := by
    have : IsIso (simplicialULiftExpComparison.{u, u + 1} C.1 D.1) :=
      isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
    exact ((CategoryTheory.isIso_iff_bijective _).1 inferInstance).1
  exact ULift.up_injective (hMono (hEq.trans hExp.symm))

private theorem areHomotopic_of_catInfinityHom_edge {C D : SmallQuasicategory.{u}}
    {v w : (C ⟶[SSet.{u + 1}] D) _⦋0⦌} (e : Edge v w) :
    AreHomotopic (catInfinity.homVertexEquiv C D v) (catInfinity.homVertexEquiv C D w) := by
  let : D.1.Quasicategory := D.2
  let : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom _ _
  let φ := (catInfinity.homIsoULiftEquivalenceCore C D).hom
  let e' : Edge (φ.app (op ⦋0⦌) v) (φ.app (op ⦋0⦌) w) := e.map φ
  let eDown : Edge (ULift.down (φ.app (op ⦋0⦌) v)).val (ULift.down (φ.app (op ⦋0⦌) w)).val :=
    Edge.mk (ULift.down e'.edge).val
      (congrArg (fun z ↦ (ULift.down z).val) e'.src_eq)
      (congrArg (fun z ↦ (ULift.down z).val) e'.tgt_eq)
  have hIso : IsIso (HomotopyCategory.homMk eDown) :=
    (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk eDown).1
      (ULift.down e'.edge).property
  rw [areHomotopic_iff_nonempty_iso, ← homIsoULiftEquivalenceCore_vertex v,
    ← homIsoULiftEquivalenceCore_vertex w]
  exact ⟨@asIso _ _ _ _ (HomotopyCategory.homMk eDown) hIso⟩

/-- Every Hom subcomplex `colimitPreservingHom 𝒦 C D` is a Kan complex (it is a union of path
components of the Kan complex `C ⟶[SSet.{u + 1}] D`). -/
theorem kanComplex_colimitPreservingHom (𝒦 : ObjectProperty SSet.{u})
    (C D : SmallQuasicategory.{u}) : (colimitPreservingHom 𝒦 C D : SSet.{u + 1}).KanComplex := by
  let : D.1.Quasicategory := D.2
  let A : SSet.{u + 1} := C ⟶[SSet.{u + 1}] D
  let B := colimitPreservingHom 𝒦 C D
  refine (kanComplex_iff_hornFilling (B : SSet.{u + 1})).2 fun n i f ↦ ?_
  obtain ⟨τ, hτ⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ B.ι)
  have hRange : Subcomplex.range τ ≤ B := by
    refine range_le_fullSubcategory_of_vertices
      (fun x ↦ PreservesColimitsIndexedBy 𝒦 (catInfinity.homVertexEquiv C D (HomotopyCategory.objEquiv x)))
      τ fun v ↦ ?_
    let wi : (Δ[n + 1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.{u + 1}.symm i
    have hwiMem : wi ∈ (horn (n + 1) i : (Δ[n + 1] : SSet.{u + 1}).Subcomplex).obj (op ⦋0⦌) := by
      have hExists : ∃ j : Fin (n + 2), j ≠ i := by
        by_cases h0 : (0 : Fin (n + 2)) = i
        · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
          have hv : (1 : ℕ) = 0 := congrArg Fin.val (h.trans h0.symm)
          omega
        · exact ⟨0, h0⟩
      obtain ⟨j, hj⟩ := hExists
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j, hj, ?_⟩
      rintro ⟨k, hk⟩
      have hk0 : k = 0 := Fin.eq_zero k
      subst hk0
      have hw0 : wi 0 = i := stdSimplex.obj₀Equiv.{u + 1}.apply_symm_apply i
      exact hj (hk.symm.trans hw0)
    have hwiPres : PreservesColimitsIndexedBy 𝒦
        (catInfinity.homVertexEquiv C D (τ.app (op ⦋0⦌) wi)) := by
      have hEq := ConcreteCategory.congr_hom (CC := fun T : Type (u + 1) ↦ T)
        (NatTrans.congr_app hτ (op ⦋0⦌)) ⟨wi, hwiMem⟩
      change τ.app (op ⦋0⦌) wi = (f.app (op ⦋0⦌) ⟨wi, hwiMem⟩).val at hEq
      rw [hEq]
      exact (mem_colimitPreservingHom_zero 𝒦 C D _).1 (f.app (op ⦋0⦌) ⟨wi, hwiMem⟩).property
    rcases le_total (stdSimplex.obj₀Equiv v) i with hle | hle
    · let eMap : (Δ[1] : SSet.{u + 1}) ⟶ Δ[n + 1] :=
        stdSimplex.map (SimplexCategory.mkHom ⟨fun t ↦ if t = 0 then stdSimplex.obj₀Equiv v else i,
          fun a b hab ↦ by
            fin_cases a <;> fin_cases b
            · exact le_rfl
            · exact hle
            · exact absurd hab (by decide)
            · exact le_rfl⟩)
      let e : Edge (τ.app (op ⦋0⦌) v) (τ.app (op ⦋0⦌) wi) :=
        Edge.mk (SSet.yonedaEquiv (eMap ≫ τ))
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
            congr 1; apply stdSimplex.ext; intro r; fin_cases r; rfl)
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
            congr 1)
      exact hwiPres.of_areHomotopic (areHomotopic_of_catInfinityHom_edge e).symm
    · let eMap : (Δ[1] : SSet.{u + 1}) ⟶ Δ[n + 1] :=
        stdSimplex.map (SimplexCategory.mkHom ⟨fun t ↦ if t = 0 then i else stdSimplex.obj₀Equiv v,
          fun a b hab ↦ by
            fin_cases a <;> fin_cases b
            · exact le_rfl
            · exact hle
            · exact absurd hab (by decide)
            · exact le_rfl⟩)
      let e : Edge (τ.app (op ⦋0⦌) wi) (τ.app (op ⦋0⦌) v) :=
        Edge.mk (SSet.yonedaEquiv (eMap ≫ τ))
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
            congr 1; apply stdSimplex.ext; intro r; fin_cases r; rfl)
          (by
            rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
            congr 1; apply stdSimplex.ext; intro r; fin_cases r; rfl)
      exact hwiPres.of_areHomotopic (areHomotopic_of_catInfinityHom_edge e)
  refine ⟨Subcomplex.lift τ hRange, ?_⟩
  apply (cancel_mono B.ι).1
  rw [Category.assoc, Subcomplex.lift_ι]
  exact hτ

/-- The simplicial enrichment on `ColimitQuasicategory 𝒦` whose Hom from `C` to `D` is the Kan
complex `colimitPreservingHom 𝒦 C.1 D.1`. -/
@[expose, instance_reducible]
def colimitQuasicategoryEnrichedCategory (𝒦 : ObjectProperty SSet.{u}) :
    EnrichedCategory SSet.{u + 1} (ColimitQuasicategory 𝒦) where
  Hom C D := (colimitPreservingHom 𝒦 C.1 D.1 : SSet.{u + 1})
  id C := Subcomplex.lift (eId SSet.{u + 1} C.1) (by
    apply range_le_fullSubcategory_of_vertices
    intro _
    have hId : (eId SSet.{u + 1} C.1).app (op ⦋0⦌) PUnit.unit =
        (catInfinity.homVertexEquiv C.1 C.1).symm (𝟙 C.1.1) := by
      rw [← catInfinity.homPointEquiv_id C.1]
      rfl
    change PreservesColimitsIndexedBy 𝒦
      (catInfinity.homVertexEquiv C.1 C.1 ((eId SSet.{u + 1} C.1).app (op ⦋0⦌) PUnit.unit))
    rw [hId, Equiv.apply_symm_apply]
    exact PreservesColimitsIndexedBy.id 𝒦 C.1.1)
  comp C D E := Subcomplex.lift
    (((colimitPreservingHom 𝒦 C.1 D.1).ι ⊗ₘ (colimitPreservingHom 𝒦 D.1 E.1).ι) ≫
      eComp SSet.{u + 1} C.1 D.1 E.1) (by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨f, g⟩
    have hf : PreservesColimitsIndexedBy 𝒦 (catInfinity.homVertexEquiv C.1 D.1 f.val) :=
      (mem_colimitPreservingHom_zero 𝒦 C.1 D.1 f.val).1 f.property
    have hg : PreservesColimitsIndexedBy 𝒦 (catInfinity.homVertexEquiv D.1 E.1 g.val) :=
      (mem_colimitPreservingHom_zero 𝒦 D.1 E.1 g.val).1 g.property
    have hComp : (eComp SSet.{u + 1} C.1 D.1 E.1).app (op ⦋0⦌) (f.val, g.val) =
        (catInfinity.homVertexEquiv C.1 E.1).symm
          (catInfinity.homVertexEquiv C.1 D.1 f.val ≫ catInfinity.homVertexEquiv D.1 E.1 g.val) := by
      rw [← catInfinity.homVertexEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change PreservesColimitsIndexedBy 𝒦 (catInfinity.homVertexEquiv C.1 E.1
      ((eComp SSet.{u + 1} C.1 D.1 E.1).app (op ⦋0⦌) (f.val, g.val)))
    rw [hComp, Equiv.apply_symm_apply]
    exact hf.comp hg)
  id_comp C D := by
    apply (cancel_mono (colimitPreservingHom 𝒦 C.1 D.1).ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Category.id_comp,
      tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  comp_id C D := by
    apply (cancel_mono (colimitPreservingHom 𝒦 C.1 D.1).ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Subcomplex.lift_ι,
      tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
  assoc B C D E := by
    apply (cancel_mono (colimitPreservingHom 𝒦 B.1 E.1).ι).1
    let ιBC := (colimitPreservingHom 𝒦 B.1 C.1).ι
    let ιCD := (colimitPreservingHom 𝒦 C.1 D.1).ι
    let ιDE := (colimitPreservingHom 𝒦 D.1 E.1).ι
    simp only [Category.assoc, Subcomplex.lift_ι]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Category.id_comp,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Subcomplex.lift_ι]
    have hL : (α_ _ _ _).inv ≫ ((ιBC ⊗ₘ ιCD) ≫ eComp SSet.{u + 1} B.1 C.1 D.1 ⊗ₘ ιDE) =
        ((ιBC ⊗ₘ (ιCD ⊗ₘ ιDE)) ≫ (α_ _ _ _).inv) ≫ (eComp SSet.{u + 1} B.1 C.1 D.1 ▷ _) := by
      rw [← tensorHom_id (eComp SSet.{u + 1} B.1 C.1 D.1),
        ← Category.comp_id ιDE, ← tensorHom_comp_tensorHom, ← Category.assoc,
        associator_inv_naturality, Category.assoc]
      rfl
    have hR : (ιBC ⊗ₘ (ιCD ⊗ₘ ιDE) ≫ eComp SSet.{u + 1} C.1 D.1 E.1) =
        (ιBC ⊗ₘ (ιCD ⊗ₘ ιDE)) ≫ (_ ◁ eComp SSet.{u + 1} C.1 D.1 E.1) := by
      rw [← id_tensorHom, ← Category.comp_id ιBC, ← tensorHom_comp_tensorHom, Category.comp_id]
    change ((α_ _ _ _).inv ≫ ((ιBC ⊗ₘ ιCD) ≫ eComp SSet.{u + 1} B.1 C.1 D.1 ⊗ₘ ιDE)) ≫
        eComp SSet.{u + 1} B.1 D.1 E.1 =
      (ιBC ⊗ₘ (ιCD ⊗ₘ ιDE) ≫ eComp SSet.{u + 1} C.1 D.1 E.1) ≫ eComp SSet.{u + 1} B.1 C.1 E.1
    rw [hL, hR, Category.assoc, Category.assoc, e_assoc SSet.{u + 1} B.1 C.1 D.1 E.1, Category.assoc]

/-- The locally Kan simplicial category `Cat_∞^{𝒦, Δ}` of `u`-small quasicategories admitting
`𝒦`-indexed colimits and `𝒦`-colimit-preserving functors. -/
@[expose]
def catInfinityColimitSimplicial (𝒦 : ObjectProperty SSet.{u}) : SmallSimplicialCategory.{u + 1} :=
  @EnrichedCat.of SSet.{u + 1} _ _ (ColimitQuasicategory 𝒦)
    (colimitQuasicategoryEnrichedCategory 𝒦)

/-- The `∞`-category `Cat_∞^{𝒦}` (HTT Corollary 5.3.6.10): the simplicial nerve of
`catInfinityColimitSimplicial 𝒦`. -/
@[expose]
def catInfinityColimit (𝒦 : ObjectProperty SSet.{u}) : SSet.{u + 1} :=
  (N).obj (catInfinityColimitSimplicial 𝒦)

/-- `Cat_∞^{𝒦}` is a quasicategory, as the simplicial nerve of a locally Kan simplicial category. -/
theorem quasicategory_catInfinityColimit (𝒦 : ObjectProperty SSet.{u}) :
    (catInfinityColimit 𝒦).Quasicategory :=
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (catInfinityColimitSimplicial 𝒦))
    _ _ (fun C D ↦ kanComplex_colimitPreservingHom 𝒦 C.1 D.1)

private theorem eId_colimitQuasicategory_ι (𝒦 : ObjectProperty SSet.{u})
    (C : catInfinityColimitSimplicial 𝒦) :
    eId SSet.{u + 1} C ≫ (colimitPreservingHom 𝒦 C.1 C.1).ι = eId SSet.{u + 1} C.1 := by
  dsimp only [eId, catInfinityColimitSimplicial, colimitQuasicategoryEnrichedCategory]
  exact Subcomplex.lift_ι _ _

private theorem eComp_colimitQuasicategory_ι (𝒦 : ObjectProperty SSet.{u})
    (C D E : catInfinityColimitSimplicial 𝒦) :
    eComp SSet.{u + 1} C D E ≫ (colimitPreservingHom 𝒦 C.1 E.1).ι =
      ((colimitPreservingHom 𝒦 C.1 D.1).ι ⊗ₘ (colimitPreservingHom 𝒦 D.1 E.1).ι) ≫
        eComp SSet.{u + 1} C.1 D.1 E.1 := by
  dsimp only [eComp, catInfinityColimitSimplicial, colimitQuasicategoryEnrichedCategory]
  exact Subcomplex.lift_ι _ _

/-- For `𝒦 ≤ 𝒦'`, the simplicial inclusion `Cat_∞^{𝒦', Δ} ⟶ Cat_∞^{𝒦, Δ}`. -/
@[expose]
def catInfinityColimitSimplicialInclusion {𝒦 𝒦' : ObjectProperty SSet.{u}} (hK : 𝒦 ≤ 𝒦') :
    catInfinityColimitSimplicial 𝒦' ⟶ catInfinityColimitSimplicial 𝒦 where
  obj C := ⟨C.1, fun _ hL d ↦ C.2 (hK _ hL) d⟩
  map C D := Subcomplex.lift (colimitPreservingHom 𝒦' C.1 D.1).ι (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv := (mem_colimitPreservingHom_zero 𝒦' C.1 D.1 v.val).1 v.property
    exact fun _ hL q hq ↦ hv (hK _ hL) q hq)
  map_id C := by
    apply (cancel_mono (colimitPreservingHom 𝒦 C.1 C.1).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (eId_colimitQuasicategory_ι 𝒦' C).trans
      (eId_colimitQuasicategory_ι 𝒦 ⟨C.1, fun _ hL d ↦ C.2 (hK _ hL) d⟩).symm
  map_comp C D E := by
    apply (cancel_mono (colimitPreservingHom 𝒦 C.1 E.1).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc,
      eComp_colimitQuasicategory_ι 𝒦' C D E,
      eComp_colimitQuasicategory_ι 𝒦 ⟨C.1, _⟩ ⟨D.1, _⟩ ⟨E.1, _⟩,
      tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

/-- For `𝒦 ≤ 𝒦'`, the inclusion of `∞`-categories `Cat_∞^{𝒦'} ⟶ Cat_∞^{𝒦}`
(HTT Corollary 5.3.6.10). -/
@[expose]
def catInfinityColimitInclusion {𝒦 𝒦' : ObjectProperty SSet.{u}} (hK : 𝒦 ≤ 𝒦') :
    catInfinityColimit 𝒦' ⟶ catInfinityColimit 𝒦 :=
  (N).map (catInfinityColimitSimplicialInclusion hK)

/-- The canonical simplicial subcategory inclusion `Cat_∞^{𝒦, Δ} ⟶ Cat_∞^Δ`. -/
def catInfinityColimitSimplicialToCatInfinity (𝒦 : ObjectProperty SSet.{u}) :
    catInfinityColimitSimplicial 𝒦 ⟶ catInfinitySimplicial.{u} where
  obj C := C.1
  map C D := (colimitPreservingHom 𝒦 C.1 D.1).ι
  map_id C := eId_colimitQuasicategory_ι 𝒦 C
  map_comp C D E := eComp_colimitQuasicategory_ι 𝒦 C D E

/-- The canonical subcategory inclusion `Cat_∞^{𝒦} ⟶ Cat_∞` (HTT Corollary 5.3.6.10). -/
@[expose]
def catInfinityColimitToCatInfinity (𝒦 : ObjectProperty SSet.{u}) :
    catInfinityColimit 𝒦 ⟶ catInfinity.{u} :=
  (N).map (catInfinityColimitSimplicialToCatInfinity 𝒦)

@[reassoc]
theorem catInfinityColimitInclusion_comp_toCatInfinity
    {𝒦 𝒦' : ObjectProperty SSet.{u}} (hK : 𝒦 ≤ 𝒦') :
    catInfinityColimitInclusion hK ≫ catInfinityColimitToCatInfinity 𝒦 =
      catInfinityColimitToCatInfinity 𝒦' := by
  have hSimp : catInfinityColimitSimplicialInclusion hK ≫
      catInfinityColimitSimplicialToCatInfinity 𝒦 =
      catInfinityColimitSimplicialToCatInfinity 𝒦' := by
    refine EnrichedFunctor.ext _ (fun C ↦ show C.1 = C.1 from rfl) (fun C D ↦ ?_)
    simp only [eqToHom_refl, Category.comp_id]
    change (catInfinityColimitSimplicialInclusion hK).map C D ≫
        (colimitPreservingHom 𝒦 C.1 D.1).ι =
      (colimitPreservingHom 𝒦' C.1 D.1).ι
    dsimp only [catInfinityColimitSimplicialInclusion]
    exact Subcomplex.lift_ι _ _
  dsimp only [catInfinityColimitInclusion, catInfinityColimitToCatInfinity]
  rw [← (N).map_comp, hSimp]

private def catInfinityColimitBotSimplicialIso :
    catInfinityColimitSimplicial (⊥ : ObjectProperty SSet.{u}) ≅ catInfinitySimplicial.{u} :=
  let invSimp : catInfinitySimplicial.{u} ⟶
      catInfinityColimitSimplicial (⊥ : ObjectProperty SSet.{u}) :=
    { obj := fun C ↦ ⟨C, fun _ hK _ ↦ False.elim hK⟩
      map := fun C D ↦ Subcomplex.lift (𝟙 (C ⟶[SSet.{u + 1}] D)) (by
        apply range_le_fullSubcategory_of_vertices
        intro _ _ hK
        exact False.elim hK)
      map_id := fun C ↦ by
        apply (cancel_mono (colimitPreservingHom (⊥ : ObjectProperty SSet.{u}) C C).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id]
        exact (eId_colimitQuasicategory_ι (⊥ : ObjectProperty SSet.{u})
          ⟨C, fun _ hK _ ↦ False.elim hK⟩).symm
      map_comp := fun C D E ↦ by
        apply (cancel_mono (colimitPreservingHom (⊥ : ObjectProperty SSet.{u}) C E).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.assoc,
          eComp_colimitQuasicategory_ι (⊥ : ObjectProperty SSet.{u})
            ⟨C, _⟩ ⟨D, _⟩ ⟨E, _⟩,
          tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
          tensorHom_id, id_whiskerRight, Category.id_comp] }
  { hom := catInfinityColimitSimplicialToCatInfinity ⊥
    inv := invSimp
    hom_inv_id := by
      refine EnrichedFunctor.ext _
        (fun C ↦ Subtype.ext (show C.1 = C.1 from rfl)) (fun C D ↦ ?_)
      apply (cancel_mono (colimitPreservingHom (⊥ : ObjectProperty SSet.{u}) C.1 D.1).ι).1
      rcases C with ⟨C₀, hC₀⟩
      rcases D with ⟨D₀, hD₀⟩
      have hEqC : (fun _ (hK : (⊥ : ObjectProperty SSet.{u}) _) _ ↦ False.elim hK) = hC₀ :=
        Subsingleton.elim _ _
      have hEqD : (fun _ (hK : (⊥ : ObjectProperty SSet.{u}) _) _ ↦ False.elim hK) = hD₀ :=
        Subsingleton.elim _ _
      subst hEqC hEqD
      simp only [eqToHom_refl, Category.comp_id]
      change ((colimitPreservingHom ⊥ C₀ D₀).ι ≫ invSimp.map ⟨C₀, _⟩ ⟨D₀, _⟩) ≫
          (colimitPreservingHom ⊥ C₀ D₀).ι = 𝟙 _ ≫ (colimitPreservingHom ⊥ C₀ D₀).ι
      dsimp only [invSimp]
      rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      refine EnrichedFunctor.ext _ (fun C ↦ show C = C from rfl) (fun C D ↦ ?_)
      simp only [eqToHom_refl, Category.comp_id]
      change invSimp.map C D ≫ (colimitPreservingHom ⊥ C D).ι = 𝟙 _
      dsimp only [invSimp]
      exact Subcomplex.lift_ι _ _ }

/-- For `𝒦 = ⊥` (empty collection of shapes), `Cat_∞^{⊥}` is canonically isomorphic to `Cat_∞` via
`catInfinityColimitToCatInfinity ⊥`. -/
def catInfinityColimitBotIso :
    catInfinityColimit (⊥ : ObjectProperty SSet.{u}) ≅ catInfinity.{u} :=
  (N).mapIso catInfinityColimitBotSimplicialIso

theorem catInfinityColimitBotIso_hom :
    catInfinityColimitBotIso.{u}.hom = catInfinityColimitToCatInfinity ⊥ := by
  dsimp only [catInfinityColimitBotIso, catInfinityColimitBotSimplicialIso,
    catInfinityColimitToCatInfinity, Functor.mapIso_hom]

/-- Every Hom Kan complex of `catInfinityColimitSimplicial 𝒦` is literally isomorphic to the
universe lift of the equivalence core of `functorsPreservingColimits 𝒦 C.1 D.1`. -/
def colimitPreservingHomIso (𝒦 : ObjectProperty SSet.{u}) (C D : SmallQuasicategory.{u}) :
    (colimitPreservingHom 𝒦 C D : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj
        (equivalenceCore (functorsPreservingColimits 𝒦 C.1 D.1 : SSet.{u}) : SSet.{u}) := by
  let : D.1.Quasicategory := D.2
  let : ((ihom C.1).obj D.1).Quasicategory := quasicategory_ihom _ _
  let L := SSet.uliftFunctor.{u + 1, u}
  let F := functorsPreservingColimits 𝒦 C.1 D.1
  let eAmb := catInfinity.homIsoULiftEquivalenceCore C D
  let incl : (equivalenceCore (F : SSet.{u}) : SSet.{u}) ⟶
      (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u}) :=
    equivalenceCoreMap F.ι
  have hInclMono : Mono incl := by
    have hComp : incl ≫ (equivalenceCore ((ihom C.1).obj D.1)).ι =
        (equivalenceCore (F : SSet.{u})).ι ≫ F.ι := equivalenceCoreMap_ι F.ι
    have : Mono ((equivalenceCore (F : SSet.{u})).ι ≫ F.ι) := mono_comp _ _
    rw [← hComp] at this
    exact mono_of_mono incl (equivalenceCore ((ihom C.1).obj D.1)).ι
  have hMemCore (n : SimplexCategoryᵒᵖ) (σ : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{u}).obj n) :
      σ.val ∈ F.obj n → ∃ τ : (equivalenceCore (F : SSet.{u}) : SSet.{u}).obj n, incl.app n τ = σ := by
    intro hσF
    have hTau : (⟨σ.val, hσF⟩ : (F : SSet.{u}).obj n) ∈ (equivalenceCore (F : SSet.{u})).obj n := by
      intro θ
      have hInv := σ.property θ
      let eF : Edge _ _ := Edge.mk' ((F : SSet.{u}).map θ.op ⟨σ.val, hσF⟩)
      have hIsoAmb : IsIso (HomotopyCategory.homMk (eF.map F.ι)) :=
        (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk (eF.map F.ι)).1
          (SSet.edge_mem_equivalenceCore_iff.2 hInv)
      let : (F : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
      have hRefl : (mapHomotopyCategory F.ι).ReflectsIsomorphisms :=
        (isFullyFaithful_fullSubcategory_ι (C := (ihom C.1).obj D.1)
          (fun x ↦ PreservesColimitsIndexedBy 𝒦
            ((functionSpaceVertexEquiv C.1 D.1).symm (HomotopyCategory.objEquiv x)))).ordinary.some.reflectsIsomorphisms
      have : IsIso ((mapHomotopyCategory F.ι).map (HomotopyCategory.homMk eF)) := by
        simpa only [mapHomotopyCategory_map_homMk] using hIsoAmb
      have hIsoF : IsIso (HomotopyCategory.homMk eF) :=
        isIso_of_reflects_iso (HomotopyCategory.homMk eF) (mapHomotopyCategory F.ι)
      exact SSet.edge_mem_equivalenceCore_iff.1
        ((LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk eF).2 hIsoF)
    exact ⟨⟨⟨σ.val, hσF⟩, hTau⟩, Subtype.ext rfl⟩
  have hSubObj (n : SimplexCategoryᵒᵖ) (x : (colimitPreservingHom 𝒦 C D : SSet.{u + 1}).obj n) :
      (ULift.down (eAmb.hom.app n x.val)).val ∈ (functorsPreservingColimits 𝒦 C.1 D.1).obj n := by
    have hVerts : ∀ i : ⦋0⦌ ⟶ n.unop,
        ((ihom C.1).obj D.1).map i.op (ULift.down (eAmb.hom.app n x.val)).val ∈
          (functorsPreservingColimits 𝒦 C.1 D.1).obj (op ⦋0⦌) := by
      intro i
      let vi : (C ⟶[SSet.{u + 1}] D) _⦋0⦌ := (C ⟶[SSet.{u + 1}] D).map i.op x.val
      have hvi : vi ∈ (colimitPreservingHom 𝒦 C D).obj (op ⦋0⦌) :=
        ((colimitPreservingHom 𝒦 C D : SSet.{u + 1}).map i.op x).property
      have hPres : PreservesColimitsIndexedBy 𝒦 (catInfinity.homVertexEquiv C D vi) :=
        (mem_colimitPreservingHom_zero 𝒦 C D vi).1 hvi
      have hNat : ((ihom C.1).obj D.1).map i.op (ULift.down (eAmb.hom.app n x.val)).val =
          (ULift.down (eAmb.hom.app (op ⦋0⦌) vi)).val := by
        have hn := ConcreteCategory.congr_hom (eAmb.hom.naturality i.op) x.val
        exact congrArg (fun z ↦ (ULift.down z).val) hn.symm
      rw [hNat, homIsoULiftEquivalenceCore_vertex vi]
      exact (functionSpaceVertexEquiv_mem_functorsPreservingColimits _).2 hPres
    exact (mem_fullSubcategory_obj _ _).2 fun i ↦
      (mem_fullSubcategory_obj_zero _ _).1 (hVerts i)
  have hLiftInclMono : Mono (L.map incl) := by
    have : ∀ n, Mono ((L.map incl).app n) := fun n ↦ (CategoryTheory.mono_iff_injective _).2 fun a b hab ↦ by
      have hf : Function.Injective (incl.app n) := (CategoryTheory.mono_iff_injective _).1 inferInstance
      exact ULift.ext (hf (congrArg ULift.down hab))
    exact NatTrans.mono_of_mono_app (L.map incl)
  let toFun : (colimitPreservingHom 𝒦 C D : SSet.{u + 1}) ⟶
      L.obj (equivalenceCore (F : SSet.{u}) : SSet.{u}) :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        ULift.up (Classical.choose (hMemCore n (ULift.down (eAmb.hom.app n x.val)) (hSubObj n x)))
      naturality := fun m n g ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        have hMonoApp : Function.Injective ((L.map incl).app n) :=
          (CategoryTheory.mono_iff_injective _).1 inferInstance
        apply hMonoApp
        change ULift.up (incl.app n (Classical.choose _)) =
          ULift.up (incl.app n ((equivalenceCore (F : SSet.{u}) : SSet.{u}).map g (Classical.choose _)))
        congr 1
        have hSpec1 := Classical.choose_spec
          (hMemCore n (ULift.down (eAmb.hom.app n ((colimitPreservingHom 𝒦 C D : SSet.{u + 1}).map g x).val))
            (hSubObj n _))
        have hSpec2 := Classical.choose_spec
          (hMemCore m (ULift.down (eAmb.hom.app m x.val)) (hSubObj m x))
        rw [hSpec1]
        have hNatIncl := NatTrans.naturality_apply incl g
          (Classical.choose (hMemCore m (ULift.down (eAmb.hom.app m x.val)) (hSubObj m x)))
        rw [hNatIncl, hSpec2]
        have hn := NatTrans.naturality_apply eAmb.hom g x.val
        exact congrArg ULift.down hn }
  have hToFunComp : toFun ≫ L.map incl = (colimitPreservingHom 𝒦 C D).ι ≫ eAmb.hom := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    dsimp only [toFun]
    change ULift.up (incl.app n (Classical.choose
      (hMemCore n (ULift.down (eAmb.hom.app n x.val)) (hSubObj n x)))) = eAmb.hom.app n x.val
    rw [Classical.choose_spec (hMemCore n (ULift.down (eAmb.hom.app n x.val)) (hSubObj n x))]
    rfl
  let invFun : L.obj (equivalenceCore (F : SSet.{u}) : SSet.{u}) ⟶
      (colimitPreservingHom 𝒦 C D : SSet.{u + 1}) :=
    Subcomplex.lift (L.map incl ≫ eAmb.inv) (by
      apply range_le_fullSubcategory_of_vertices
      intro τ
      have hComp := ConcreteCategory.congr_hom (CC := fun T : Type (u + 1) ↦ T)
        (NatTrans.congr_app eAmb.inv_hom_id (op ⦋0⦌)) ((L.map incl).app (op ⦋0⦌) τ)
      have hEq : (ULift.down (eAmb.hom.app (op ⦋0⦌) (eAmb.inv.app (op ⦋0⦌) ((L.map incl).app (op ⦋0⦌) τ)))).val =
          (ULift.down τ).val.val := congrArg (fun z ↦ (ULift.down z).val) hComp
      rw [homIsoULiftEquivalenceCore_vertex] at hEq
      have hMem := (ULift.down τ).val.property
      rw [← hEq, functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hMem
      exact hMem)
  refine
    { hom := toFun
      inv := invFun
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono (colimitPreservingHom 𝒦 C D).ι).1
    rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, hToFunComp,
      Category.assoc, eAmb.hom_inv_id, Category.comp_id]
  · apply (cancel_mono (L.map incl)).1
    rw [Category.id_comp, Category.assoc, hToFunComp, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, eAmb.inv_hom_id, Category.comp_id]

@[reassoc]
theorem colimitPreservingHomIso_hom_comp (𝒦 : ObjectProperty SSet.{u})
    (C D : SmallQuasicategory.{u}) :
    (colimitPreservingHomIso 𝒦 C D).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1 D.1).ι) =
      (colimitPreservingHom 𝒦 C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C D).hom := by
  have hInv : (colimitPreservingHomIso 𝒦 C D).inv ≫ (colimitPreservingHom 𝒦 C D).ι =
      (SSet.uliftFunctor.{u + 1, u}).map
          (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1 D.1).ι) ≫
        (catInfinity.homIsoULiftEquivalenceCore C D).inv := by
    dsimp only [colimitPreservingHomIso]
    exact Subcomplex.lift_ι _ _
  calc
    (colimitPreservingHomIso 𝒦 C D).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1 D.1).ι) =
      (colimitPreservingHomIso 𝒦 C D).hom ≫
        ((SSet.uliftFunctor.{u + 1, u}).map
          (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1 D.1).ι) ≫
          (catInfinity.homIsoULiftEquivalenceCore C D).inv) ≫
        (catInfinity.homIsoULiftEquivalenceCore C D).hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (colimitPreservingHomIso 𝒦 C D).hom ≫
        ((colimitPreservingHomIso 𝒦 C D).inv ≫ (colimitPreservingHom 𝒦 C D).ι) ≫
        (catInfinity.homIsoULiftEquivalenceCore C D).hom := by
      rw [hInv]
    _ = (colimitPreservingHom 𝒦 C D).ι ≫ (catInfinity.homIsoULiftEquivalenceCore C D).hom := by
      rw [← Category.assoc, Iso.hom_inv_id_assoc]

/-! ### Section 3: HTT Definition 5.3.6.5 and Kan mapping-space equivalences -/

/-- **HTT Definition 5.3.6.5.** Thin alias for `HigherToposTheory.colimitDiagramsIndexedBy`, the
collection of all `𝒦`-indexed colimit diagrams in `C`. -/
abbrev colimitDiagrams (𝒦 : ObjectProperty SSet.{u}) (C : SSet.{u}) : DiagramCollection C :=
  HigherToposTheory.colimitDiagramsIndexedBy 𝒦 C

/-- Carrying `colimitDiagramsIndexedBy 𝒦 C` to colimit diagrams is literally preserving
`𝒦`-indexed colimits. -/
theorem carriesToColimits_colimitDiagrams_iff (𝒦 : ObjectProperty SSet.{u})
    {C D : SSet.{u}} (f : C ⟶ D) :
    CarriesToColimits (colimitDiagramsIndexedBy 𝒦 C) f ↔ PreservesColimitsIndexedBy 𝒦 f :=
  HigherToposTheory.carriesToColimits_colimitDiagramsIndexedBy

/-- The full subcomplex of functors carrying `colimitDiagramsIndexedBy 𝒦 C` to colimit diagrams
coincides literally with `functorsPreservingColimits 𝒦 C D`. -/
theorem functorsCarryingToColimits_colimitDiagrams (𝒦 : ObjectProperty SSet.{u})
    (C D : SSet.{u}) :
    functorsCarryingToColimits (colimitDiagramsIndexedBy 𝒦 C) D =
      functorsPreservingColimits 𝒦 C D := by
  ext n x
  simp only [functorsCarryingToColimits, functorsPreservingColimits, mem_fullSubcategory_obj,
    HigherToposTheory.carriesToColimits_colimitDiagramsIndexedBy]

/-- The point of `colimitPreservingHom 𝒦 C D` corresponding to a `𝒦`-colimit-preserving functor. -/
def colimitPreservingPoint {𝒦 : ObjectProperty SSet.{u}} {C D : SmallQuasicategory.{u}}
    (f : C.1 ⟶ D.1) (hf : PreservesColimitsIndexedBy 𝒦 f) :
    𝟙_ SSet.{u + 1} ⟶ (colimitPreservingHom 𝒦 C D : SSet.{u + 1}) :=
  Subcomplex.lift (catInfinity.homPointEquiv C D f) (by
    apply range_le_fullSubcategory_of_vertices
    intro _
    have hEq : (catInfinity.homPointEquiv C D f).app (op ⦋0⦌) PUnit.unit =
        (catInfinity.homVertexEquiv C D).symm f := rfl
    change PreservesColimitsIndexedBy 𝒦
      (catInfinity.homVertexEquiv C D ((catInfinity.homPointEquiv C D f).app (op ⦋0⦌) PUnit.unit))
    rw [hEq, Equiv.apply_symm_apply]
    exact hf)

@[reassoc]
theorem colimitPreservingPoint_ι {𝒦 : ObjectProperty SSet.{u}} {C D : SmallQuasicategory.{u}}
    (f : C.1 ⟶ D.1) (hf : PreservesColimitsIndexedBy 𝒦 f) :
    colimitPreservingPoint f hf ≫ (colimitPreservingHom 𝒦 C D).ι =
      catInfinity.homPointEquiv C D f :=
  Subcomplex.lift_ι _ _

/-- **Universal mapping-space equivalence from `IsFreeCocompletion`.**
Let `𝒦 ≤ 𝒦'`, let `C : ColimitQuasicategory 𝒦`, `P : ColimitQuasicategory 𝒦'`, and suppose
`j : C.1.1 ⟶ P.1.1` satisfies `IsFreeCocompletion 𝒦' (colimitDiagrams 𝒦 C.1.1) j`. Then `j`
preserves `𝒦`-indexed colimits and for every `D : ColimitQuasicategory 𝒦'`, enriched
precomposition with `j` in `catInfinityColimitSimplicial 𝒦` is a simplicial geometric weak
equivalence `(P ⟶[Cat_∞^{𝒦'}] D) ⟶ (C ⟶[Cat_∞^{𝒦}] ι(D))`. -/
theorem simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion
    {𝒦 𝒦' : ObjectProperty SSet.{u}} (hK : 𝒦 ≤ 𝒦')
    (C : catInfinityColimitSimplicial 𝒦) (P : catInfinityColimitSimplicial 𝒦')
    (j : C.1.1 ⟶ P.1.1) (hj : IsFreeCocompletion 𝒦' (colimitDiagrams 𝒦 C.1.1) j) :
    ∃ (hjPres : PreservesColimitsIndexedBy 𝒦 j),
      ∀ D : catInfinityColimitSimplicial 𝒦',
        simplicialGeometricWeakEquivalences
          ((catInfinityColimitSimplicialInclusion hK).map P D ≫
            eHomWhiskerRight SSet.{u + 1}
              (ForgetEnrichment.homOf SSet.{u + 1}
                (colimitPreservingPoint (𝒦 := 𝒦) (C := C.1) (D := P.1) j hjPres :
                  𝟙_ SSet.{u + 1} ⟶ (C ⟶[SSet.{u + 1}]
                    (catInfinityColimitSimplicialInclusion hK).obj P)))
              (ForgetEnrichment.of SSet.{u + 1}
                ((catInfinityColimitSimplicialInclusion hK).obj D))) := by
  let : C.1.1.Quasicategory := C.1.2
  let : P.1.1.Quasicategory := P.1.2
  have hjPres : PreservesColimitsIndexedBy 𝒦 j :=
    (carriesToColimits_colimitDiagrams_iff 𝒦 j).1 hj.carriesToColimits
  refine ⟨hjPres, fun D ↦ ?_⟩
  let : D.1.1.Quasicategory := D.1.2
  let : ((ihom P.1.1).obj D.1.1).Quasicategory := quasicategory_ihom _ _
  let : ((ihom C.1.1).obj D.1.1).Quasicategory := quasicategory_ihom _ _
  let : (functorsPreservingColimits 𝒦' P.1.1 D.1.1 : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (functorsPreservingColimits 𝒦 C.1.1 D.1.1 : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (functorsCarryingToColimits (colimitDiagrams 𝒦 C.1.1) D.1.1 : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hR : ∀ x ∈ colimitDiagrams 𝒦 C.1.1, 𝒦' x.1 := fun x hx ↦ hK _ hx.1
  let r : (functorsPreservingColimits 𝒦' P.1.1 D.1.1 : SSet.{u}) ⟶
      (functorsPreservingColimits 𝒦 C.1.1 D.1.1 : SSet.{u}) :=
    freeCocompletionRestriction hR hj.carriesToColimits D.1.1 ≫
      (Subcomplex.eqToIso (functorsCarryingToColimits_colimitDiagrams 𝒦 C.1.1 D.1.1)).hom
  have hr_ι : r ≫ (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι =
      (functorsPreservingColimits 𝒦' P.1.1 D.1.1).ι ≫ (pre j).app D.1.1 := by
    dsimp only [r]
    have hEqIso : ∀ {A B : ((ihom C.1.1).obj D.1.1).Subcomplex} (h : A = B),
        (Subcomplex.eqToIso h).hom ≫ B.ι = A.ι := by
      rintro _ _ rfl; simp
    rw [Category.assoc, hEqIso (functorsCarryingToColimits_colimitDiagrams 𝒦 C.1.1 D.1.1),
      freeCocompletionRestriction_ι]
  have hr_eq : categoricalEquivalences r := by
    obtain ⟨r₀, hr₀_ι, hr₀_eq⟩ := hj.equivalence D.1.1 D.2
    have hEq : freeCocompletionRestriction hR hj.carriesToColimits D.1.1 = r₀ := by
      apply (cancel_mono (functorsCarryingToColimits (colimitDiagrams 𝒦 C.1.1) D.1.1).ι).1
      rw [freeCocompletionRestriction_ι, hr₀_ι]
    rw [show r = r₀ ≫ _ from congrArg (· ≫ _) hEq]
    exact categoricalEquivalences.comp_mem _ _ hr₀_eq (categoricalEquivalences.of_isIso _)
  let : (equivalenceCore (functorsPreservingColimits 𝒦' P.1.1 D.1.1 : SSet.{u}) : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_equivalenceCore _
  let : (equivalenceCore (functorsPreservingColimits 𝒦 C.1.1 D.1.1 : SSet.{u}) : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_equivalenceCore _
  have hCoreWeq : simplicialGeometricWeakEquivalences (equivalenceCoreMap r) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
          hr_eq))
  have hLiftWeq : simplicialGeometricWeakEquivalences
      ((SSet.uliftFunctor.{u + 1, u}).map (equivalenceCoreMap r)) :=
    (simplicialGeometricWeakEquivalences_ulift_iff _).2 hCoreWeq
  let preMap : (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1}) ⟶
      (colimitPreservingHom 𝒦 C.1 D.1 : SSet.{u + 1}) :=
    (catInfinityColimitSimplicialInclusion hK).map P D ≫
      eHomWhiskerRight SSet.{u + 1}
        (ForgetEnrichment.homOf SSet.{u + 1}
          (colimitPreservingPoint (𝒦 := 𝒦) (C := C.1) (D := P.1) j hjPres :
            𝟙_ SSet.{u + 1} ⟶ (C ⟶[SSet.{u + 1}]
              (catInfinityColimitSimplicialInclusion hK).obj P)))
        (ForgetEnrichment.of SSet.{u + 1}
          ((catInfinityColimitSimplicialInclusion hK).obj D))
  have hSq : preMap ≫ (colimitPreservingHomIso 𝒦 C.1 D.1).hom =
      (colimitPreservingHomIso 𝒦' P.1 D.1).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map (equivalenceCoreMap r) := by
    let L := SSet.uliftFunctor.{u + 1, u}
    let φC := simplicialULiftExpComparison.{u, u + 1} C.1.1 D.1.1
    let φP := simplicialULiftExpComparison.{u, u + 1} P.1.1 D.1.1
    have : IsIso φC := isIso_simplicialULiftExpComparison.{u, u + 1} C.1.1 D.1.1
    have hLiftMono : ∀ {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f], Mono (L.map f) := by
      intro X Y f _
      have : ∀ n, Mono ((L.map f).app n) := fun n ↦ (CategoryTheory.mono_iff_injective _).2 fun a b hab ↦ by
        have hf : Function.Injective (f.app n) := (CategoryTheory.mono_iff_injective _).1 inferInstance
        exact ULift.ext (hf (congrArg ULift.down hab))
      exact NatTrans.mono_of_mono_app (L.map f)
    have : Mono (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι) := by
      have hComp := equivalenceCoreMap_ι (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι
      have : Mono ((equivalenceCore _).ι ≫ (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι) :=
        mono_comp _ _
      rw [← hComp] at this
      exact mono_of_mono _ (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι
    have : Mono (L.map (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι)) :=
      hLiftMono _
    have : Mono (L.map (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι) :=
      hLiftMono _
    apply (cancel_mono (L.map (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι))).1
    apply (cancel_mono (L.map (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι)).1
    apply (cancel_mono φC).1
    rw [Category.assoc, Category.assoc, Category.assoc, colimitPreservingHomIso_hom_comp_assoc,
      catInfinity.homIsoULiftEquivalenceCore_hom_comp]
    have hRHS : (colimitPreservingHomIso 𝒦' P.1 D.1).hom ≫
        L.map (equivalenceCoreMap r) ≫
        L.map (equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι) ≫
        L.map (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι ≫ φC =
        (colimitPreservingHom 𝒦' P.1 D.1).ι ≫ catInfinity.homInclusion P.1 D.1 ≫
          (pre (L.map j)).app (L.obj D.1.1) := by
      rw [← Category.assoc (L.map (equivalenceCoreMap r)), ← L.map_comp, ← L.map_comp_assoc]
      have hCoreComp : (equivalenceCoreMap r ≫
            equivalenceCoreMap (functorsPreservingColimits 𝒦 C.1.1 D.1.1).ι) ≫
            (equivalenceCore ((ihom C.1.1).obj D.1.1)).ι =
          (equivalenceCore (functorsPreservingColimits 𝒦' P.1.1 D.1.1 : SSet.{u})).ι ≫
            (functorsPreservingColimits 𝒦' P.1.1 D.1.1).ι ≫ (pre j).app D.1.1 := by
        rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, equivalenceCoreMap_ι,
          Category.assoc, hr_ι]
      rw [hCoreComp, L.map_comp, L.map_comp, Category.assoc, Category.assoc]
      have hExpPre : L.map ((pre j).app D.1.1) ≫ φC = φP ≫ (pre (L.map j)).app (L.obj D.1.1) := by
        apply MonoidalClosed.uncurry_injective
        rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre,
          show MonoidalClosed.uncurry φC = _ from MonoidalClosed.uncurry_curry _,
          Functor.LaxMonoidal.μ_natural_right_assoc, ← L.map_comp,
          ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre,
          L.map_comp, ← Functor.LaxMonoidal.μ_natural_left_assoc]
        have hUnP : MonoidalClosed.uncurry φP =
            Functor.LaxMonoidal.μ L P.1.1 ((ihom P.1.1).obj D.1.1) ≫
              L.map ((ihom.ev P.1.1).app D.1.1) :=
          MonoidalClosed.uncurry_curry _
        rw [← hUnP, MonoidalClosed.uncurry_eq, ← MonoidalCategory.whisker_exchange_assoc]
      rw [hExpPre, ← Category.assoc (L.map (equivalenceCore _).ι),
        ← L.map_comp, ← equivalenceCoreMap_ι, L.map_comp, Category.assoc,
        ← Category.assoc (colimitPreservingHomIso 𝒦' P.1 D.1).hom,
        colimitPreservingHomIso_hom_comp, Category.assoc,
        ← Category.assoc _ φP, ← Category.assoc _ (L.map _ ≫ φP),
        catInfinity.homIsoULiftEquivalenceCore_hom_comp]
    simp only [Category.assoc]
    rw [hRHS]
    dsimp only [preMap, eHomWhiskerRight, ForgetEnrichment.of, ForgetEnrichment.homOf, eHomEquiv]
    have hInclMap : (catInfinityColimitSimplicialInclusion hK).map P D ≫
        (colimitPreservingHom 𝒦 P.1 D.1).ι = (colimitPreservingHom 𝒦' P.1 D.1).ι := by
      dsimp only [catInfinityColimitSimplicialInclusion]
      exact Subcomplex.lift_ι _ _
    have hCompI : eComp SSet.{u + 1} C
          ((catInfinityColimitSimplicialInclusion hK).obj P)
          ((catInfinityColimitSimplicialInclusion hK).obj D) ≫
        (colimitPreservingHom 𝒦 C.1 D.1).ι =
        ((colimitPreservingHom 𝒦 C.1 P.1).ι ⊗ₘ (colimitPreservingHom 𝒦 P.1 D.1).ι) ≫
          eComp SSet.{u + 1} C.1 P.1 D.1 :=
      eComp_colimitQuasicategory_ι 𝒦 C
        ((catInfinityColimitSimplicialInclusion hK).obj P)
        ((catInfinityColimitSimplicialInclusion hK).obj D)
    simp only [Category.assoc]
    change (catInfinityColimitSimplicialInclusion hK).map P D ≫
        (λ_ (colimitPreservingHom 𝒦 P.1 D.1 : SSet.{u + 1})).inv ≫
        (colimitPreservingPoint (𝒦 := 𝒦) (C := C.1) (D := P.1) j hjPres ▷
          (colimitPreservingHom 𝒦 P.1 D.1 : SSet.{u + 1})) ≫
        eComp SSet.{u + 1} C
          ((catInfinityColimitSimplicialInclusion hK).obj P)
          ((catInfinityColimitSimplicialInclusion hK).obj D) ≫
        (colimitPreservingHom 𝒦 C.1 D.1).ι ≫ catInfinity.homInclusion C.1 D.1 = _
    have hLU : (catInfinityColimitSimplicialInclusion hK).map P D ≫
        (λ_ (colimitPreservingHom 𝒦 P.1 D.1 : SSet.{u + 1})).inv =
        (λ_ (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1})).inv ≫
          (𝟙_ SSet.{u + 1} ◁ (catInfinityColimitSimplicialInclusion hK).map P D) :=
      leftUnitor_inv_naturality (show (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1}) ⟶
        (colimitPreservingHom 𝒦 P.1 D.1 : SSet.{u + 1}) from
        (catInfinityColimitSimplicialInclusion hK).map P D)
    rw [← Category.assoc (eComp SSet.{u + 1} C _ _), hCompI, Category.assoc,
      catInfinity.eComp_homInclusion, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, tensorHom_comp_tensorHom_assoc, colimitPreservingPoint_ι,
      catInfinity.homPointEquiv_homInclusion,
      ← Category.assoc ((catInfinityColimitSimplicialInclusion hK).map P D),
      hLU, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, ← Category.assoc ((catInfinityColimitSimplicialInclusion hK).map P D),
      hInclMap]
    have hPreComp : (λ_ (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1})).inv ≫
        (curry' (L.map j) ⊗ₘ
          ((colimitPreservingHom 𝒦' P.1 D.1).ι ≫ catInfinity.homInclusion P.1 D.1)) ≫
        MonoidalClosed.comp (L.obj C.1.1) (L.obj P.1.1) (L.obj D.1.1) =
        ((colimitPreservingHom 𝒦' P.1 D.1).ι ≫ catInfinity.homInclusion P.1 D.1) ≫
          (pre (L.map j)).app (L.obj D.1.1) := by
      apply MonoidalClosed.uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
        MonoidalClosed.uncurry_pre]
      have hUnComp : MonoidalClosed.uncurry
          (MonoidalClosed.comp (L.obj C.1.1) (L.obj P.1.1) (L.obj D.1.1)) =
          (α_ (L.obj C.1.1) ((ihom (L.obj C.1.1)).obj (L.obj P.1.1))
            ((ihom (L.obj P.1.1)).obj (L.obj D.1.1))).inv ≫
          ((ihom.ev (L.obj C.1.1)).app (L.obj P.1.1) ▷
            ((ihom (L.obj P.1.1)).obj (L.obj D.1.1))) ≫
          (ihom.ev (L.obj P.1.1)).app (L.obj D.1.1) := by
        rw [MonoidalClosed.comp, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose]
      rw [hUnComp]
      have hEval : (L.obj C.1.1 ◁ (λ_ (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1})).inv) ≫
          (L.obj C.1.1 ◁ (curry' (L.map j) ⊗ₘ
            ((colimitPreservingHom 𝒦' P.1 D.1).ι ≫ catInfinity.homInclusion P.1 D.1))) ≫
          (α_ (L.obj C.1.1) ((ihom (L.obj C.1.1)).obj (L.obj P.1.1))
            ((ihom (L.obj P.1.1)).obj (L.obj D.1.1))).inv ≫
          ((ihom.ev (L.obj C.1.1)).app (L.obj P.1.1) ▷
            ((ihom (L.obj P.1.1)).obj (L.obj D.1.1))) =
          (L.obj C.1.1 ◁ ((colimitPreservingHom 𝒦' P.1 D.1).ι ≫ catInfinity.homInclusion P.1 D.1)) ≫
            (L.map j ▷ ((ihom (L.obj P.1.1)).obj (L.obj D.1.1))) := by
        rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp_assoc]
        have hCur : (L.obj C.1.1 ◁ curry' (L.map j)) ≫ (ihom.ev (L.obj C.1.1)).app (L.obj P.1.1) =
            (ρ_ (L.obj C.1.1)).hom ≫ L.map j := by
          rw [← MonoidalClosed.uncurry_eq, curry', MonoidalClosed.uncurry_curry]
        rw [MonoidalCategory.associator_inv_naturality_middle_assoc]
        dsimp only [catInfinity.funSpace, catInfinity.lift, L] at hCur ⊢
        rw [← MonoidalCategory.comp_whiskerRight, hCur,
          MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.associator_inv_naturality_right_assoc,
          ← Category.assoc (SSet.uliftFunctor.{u + 1, u}.obj C.1.1 ◁ (λ_ _).inv)]
        have hTriL : (SSet.uliftFunctor.{u + 1, u}.obj C.1.1 ◁
              (λ_ (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1})).inv) ≫
            (α_ (SSet.uliftFunctor.{u + 1, u}.obj C.1.1) (𝟙_ SSet.{u + 1})
              (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1})).inv =
            (ρ_ (SSet.uliftFunctor.{u + 1, u}.obj C.1.1)).inv ▷
              (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1}) := by
          rw [Iso.comp_inv_eq, ← cancel_mono
              (SSet.uliftFunctor.{u + 1, u}.obj C.1.1 ◁
                (λ_ (colimitPreservingHom 𝒦' P.1 D.1 : SSet.{u + 1})).hom),
            Category.assoc, MonoidalCategory.triangle, ← MonoidalCategory.whiskerLeft_comp,
            Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
            ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
            MonoidalCategory.id_whiskerRight]
        rw [hTriL, MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp]
      simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev (L.obj P.1.1)).app (L.obj D.1.1)) hEval
    simpa only [Category.assoc] using hPreComp
  have hEq : preMap = (colimitPreservingHomIso 𝒦' P.1 D.1).hom ≫
      (SSet.uliftFunctor.{u + 1, u}).map (equivalenceCoreMap r) ≫
      (colimitPreservingHomIso 𝒦 C.1 D.1).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hSq
  change simplicialGeometricWeakEquivalences preMap
  rw [hEq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (MorphismProperty.of_isIso _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hLiftWeq
      (MorphismProperty.of_isIso _ _))

/-! ### Section 4: HTT Corollary 5.3.6.10 and unconditional specializations -/

/-- **Objectwise formula for any left adjoint to `Cat_∞^{𝒦'} ⟶ Cat_∞^{𝒦}`.**
If `L : Cat_∞^{𝒦} ⟶ Cat_∞^{𝒦'}` is left adjoint to `catInfinityColimitInclusion hK` and
`j : C.1.1 ⟶ P.1.1` satisfies `IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j` for
`C : ColimitQuasicategory 𝒦` and `P : ColimitQuasicategory 𝒦'`, then `L` sends the object vertex
`(vtx _).symm C` to a vertex isomorphic in `(catInfinityColimit 𝒦').HomotopyCategory` to
`(vtx _).symm P`. -/
theorem catInfinityColimitInclusion_leftAdjoint_objIso
    {𝒦 𝒦' : ObjectProperty SSet.{u}} {hK : 𝒦 ≤ 𝒦'}
    {L : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦'}
    (hL : IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion hK))
    (C : ColimitQuasicategory 𝒦) (P : ColimitQuasicategory 𝒦')
    (j : C.1.1 ⟶ P.1.1)
    (hj : IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j) :
    Nonempty
      (SSet.HomotopyCategory.mk
          (L.app (op ⦋0⦌) ((vtx (catInfinityColimitSimplicial 𝒦)).symm C)) ≅
        SSet.HomotopyCategory.mk
          ((vtx (catInfinityColimitSimplicial 𝒦')).symm P)) := by
  let : ∀ x y : catInfinityColimitSimplicial 𝒦, (x ⟶[SSet.{u + 1}] y).KanComplex :=
    fun X Y ↦ kanComplex_colimitPreservingHom 𝒦 X.1 Y.1
  let : ∀ x y : catInfinityColimitSimplicial 𝒦', (x ⟶[SSet.{u + 1}] y).KanComplex :=
    fun X Y ↦ kanComplex_colimitPreservingHom 𝒦' X.1 Y.1
  obtain ⟨hjPres, hWeq⟩ :=
    simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion hK C P j hj
  exact quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit hL C P
    (colimitPreservingPoint (𝒦 := 𝒦) (C := C.1) (D := P.1) j hjPres) hWeq

/-- **HTT Corollary 5.3.6.10.** Let `𝒦 ≤ 𝒦'` be classes of simplicial sets. Given a same-universe
family of free cocompletions `j_C : C ⟶ P_𝒦^{𝒦'}(C)` satisfying
`IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C)` for every `C ∈ Cat_∞^{𝒦}`, the inclusion
`catInfinityColimitInclusion hK : Cat_∞^{𝒦'} ⟶ Cat_∞^{𝒦}` admits a left adjoint
`L : Cat_∞^{𝒦} ⟶ Cat_∞^{𝒦'}` carrying each `C ∈ Cat_∞^{𝒦}` to an object equivalent in
`Cat_∞^{𝒦'}` to every free cocompletion `P` of `C` (`C ↦ P_𝒦^{𝒦'}(C)`). -/
theorem exists_leftAdjoint_catInfinityColimitInclusion
    {𝒦 𝒦' : ObjectProperty SSet.{u}} (hK : 𝒦 ≤ 𝒦')
    (hFree : ∀ C : ColimitQuasicategory 𝒦,
      ∃ (P : ColimitQuasicategory 𝒦') (j : C.1.1 ⟶ P.1.1),
        IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j) :
    ∃ L : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦',
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion hK) ∧
      ∀ (C : ColimitQuasicategory 𝒦) (P : ColimitQuasicategory 𝒦') (j : C.1.1 ⟶ P.1.1),
        IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) j →
          Nonempty
            (SSet.HomotopyCategory.mk
                (L.app (op ⦋0⦌) ((vtx (catInfinityColimitSimplicial 𝒦)).symm C)) ≅
              SSet.HomotopyCategory.mk
                ((vtx (catInfinityColimitSimplicial 𝒦')).symm P)) := by
  let : ∀ x y : catInfinityColimitSimplicial 𝒦, (x ⟶[SSet.{u + 1}] y).KanComplex :=
    fun C D ↦ kanComplex_colimitPreservingHom 𝒦 C.1 D.1
  let : ∀ x y : catInfinityColimitSimplicial 𝒦', (x ⟶[SSet.{u + 1}] y).KanComplex :=
    fun C D ↦ kanComplex_colimitPreservingHom 𝒦' C.1 D.1
  let F₀ (C : catInfinityColimitSimplicial 𝒦) : catInfinityColimitSimplicial 𝒦' :=
    Classical.choose (hFree C)
  let jOf (C : catInfinityColimitSimplicial 𝒦) : C.1.1 ⟶ (F₀ C).1.1 :=
    Classical.choose (Classical.choose_spec (hFree C))
  have hjOf (C : catInfinityColimitSimplicial 𝒦) :
      IsFreeCocompletion 𝒦' (colimitDiagramsIndexedBy 𝒦 C.1.1) (jOf C) :=
    Classical.choose_spec (Classical.choose_spec (hFree C))
  have hStep (C : catInfinityColimitSimplicial 𝒦) :=
    simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion hK C (F₀ C) (jOf C) (hjOf C)
  let u (C : catInfinityColimitSimplicial 𝒦) :
      𝟙_ SSet.{u + 1} ⟶ (C ⟶[SSet.{u + 1}]
        (catInfinityColimitSimplicialInclusion hK).obj (F₀ C)) :=
    colimitPreservingPoint (C := C.1) (D := (F₀ C).1) (jOf C) (Classical.choose (hStep C))
  obtain ⟨L, hL, _⟩ := exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
    (catInfinityColimitSimplicialInclusion hK) F₀ u (fun C D ↦ Classical.choose_spec (hStep C) D)
  exact ⟨L, hL, fun C P j hj ↦ catInfinityColimitInclusion_leftAdjoint_objIso hL C P j hj⟩

/-- Unconditional boundary case `𝒦 = 𝒦'`: the inclusion `Cat_∞^{𝒦} ⟶ Cat_∞^{𝒦}` is the identity
and admits the identity as a left adjoint fixing every object vertex. -/
theorem exists_leftAdjoint_catInfinityColimitInclusion_eq (𝒦 : ObjectProperty SSet.{u}) :
    ∃ L : catInfinityColimit 𝒦 ⟶ catInfinityColimit 𝒦,
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion (le_refl 𝒦)) ∧
      ∀ C : ColimitQuasicategory 𝒦,
        L.app (op ⦋0⦌) ((vtx (catInfinityColimitSimplicial 𝒦)).symm C) =
          (vtx (catInfinityColimitSimplicial 𝒦)).symm C := by
  let : (catInfinityColimit 𝒦).Quasicategory := quasicategory_catInfinityColimit 𝒦
  have hId : catInfinityColimitInclusion (le_refl 𝒦) = 𝟙 (catInfinityColimit 𝒦) := by
    have hSimp : catInfinityColimitSimplicialInclusion (le_refl 𝒦) =
        𝟙 (catInfinityColimitSimplicial 𝒦) := by
      refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun C D ↦ ?_)
      apply (cancel_mono (colimitPreservingHom 𝒦 C.1 D.1).ι).1
      simp only [eqToHom_refl, Category.comp_id]
      dsimp only [catInfinityColimitSimplicialInclusion]
      change Subcomplex.lift (colimitPreservingHom 𝒦 C.1 D.1).ι _ ≫ _ =
        𝟙 _ ≫ (colimitPreservingHom 𝒦 C.1 D.1).ι
      rw [Category.id_comp]
      exact Subcomplex.lift_ι _ _
    dsimp only [catInfinityColimitInclusion]
    rw [hSimp]
    exact CategoryTheory.Functor.map_id (N) (catInfinityColimitSimplicial 𝒦)
  refine ⟨𝟙 (catInfinityColimit 𝒦), ?_, fun _ ↦ rfl⟩
  rw [hId]
  exact isQuasicategoryLeftAdjoint_of_iso (Iso.refl _)

/-- **Unconditional presheaf universal unit (HTT Example 5.3.6.6 / Corollary 5.3.6.10).**
For every `u`-small quasicategory `C : SSet.{u}`, the presheaf `∞`-category `printedPresheaves C`
lies in `Cat_∞^{small}` (in universe `u + 1`) and `printedYonedaEmbedding C` induces a simplicial
geometric weak equivalence on every Kan mapping space into `D ∈ Cat_∞^{small}`. -/
theorem presheaf_isUniversalUnit_catInfinityColimit (C : SSet.{u}) [C.Quasicategory] :
    let CLift : catInfinityColimitSimplicial.{u + 1} (⊥ : ObjectProperty SSet.{u + 1}) :=
      ⟨⟨(SSet.uliftFunctor.{u + 1, u}).obj C,
          (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance⟩,
        fun _ hK _ ↦ False.elim hK⟩
    let PC : catInfinityColimitSimplicial.{u + 1} smallShapes.{u, u + 1} :=
      ⟨⟨printedPresheaves C, inferInstance⟩, (isFreeCocompletion_printedYonedaEmbedding C).admits⟩
    ∃ (hjPres : PreservesColimitsIndexedBy (⊥ : ObjectProperty SSet.{u + 1})
        (printedYonedaEmbedding C)),
      ∀ D : catInfinityColimitSimplicial.{u + 1} smallShapes.{u, u + 1},
        simplicialGeometricWeakEquivalences
          ((catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{u + 1}) ≤
              smallShapes.{u, u + 1})).map PC D ≫
            eHomWhiskerRight SSet.{u + 2}
              (ForgetEnrichment.homOf SSet.{u + 2}
                (colimitPreservingPoint (𝒦 := ⊥) (C := CLift.1) (D := PC.1)
                  (printedYonedaEmbedding C) hjPres :
                  𝟙_ SSet.{u + 2} ⟶ (CLift ⟶[SSet.{u + 2}]
                    (catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{u + 1}) ≤
                      smallShapes.{u, u + 1})).obj PC)))
              (ForgetEnrichment.of SSet.{u + 2}
                ((catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{u + 1}) ≤
                  smallShapes.{u, u + 1})).obj D))) := by
  let CLift : catInfinityColimitSimplicial.{u + 1} (⊥ : ObjectProperty SSet.{u + 1}) :=
    ⟨⟨(SSet.uliftFunctor.{u + 1, u}).obj C,
        (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance⟩,
      fun _ hK _ ↦ False.elim hK⟩
  let PC : catInfinityColimitSimplicial.{u + 1} smallShapes.{u, u + 1} :=
    ⟨⟨printedPresheaves C, inferInstance⟩, (isFreeCocompletion_printedYonedaEmbedding C).admits⟩
  have hColimEmpty : colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u + 1}) CLift.1.1 = ∅ := by
    ext ⟨K, q⟩
    exact ⟨fun h ↦ False.elim h.1, False.elim⟩
  have hFree : IsFreeCocompletion smallShapes.{u, u + 1}
      (colimitDiagramsIndexedBy (⊥ : ObjectProperty SSet.{u + 1}) CLift.1.1)
      (printedYonedaEmbedding C) := by
    rw [hColimEmpty]
    exact isFreeCocompletion_printedYonedaEmbedding C
  exact simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion
    (bot_le : (⊥ : ObjectProperty SSet.{u + 1}) ≤ smallShapes.{u, u + 1})
    CLift PC (printedYonedaEmbedding C) hFree

/-- Every finite discrete simplicial set in `SSet.{u + 1}` is `u`-small. -/
theorem finiteDiscreteShapes_le_smallShapes :
    finiteDiscreteShapes.{u + 1} ≤ smallShapes.{u, u + 1} := by
  rintro K ⟨A, hFin, ⟨e⟩⟩ n
  let : Finite A := hFin
  have : Finite (Fin (n.unop.len + 1) → A) := Pi.finite
  obtain ⟨m, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (Fin (n.unop.len + 1) → A)
  have hInj : Function.Injective (fun s : K.obj n ↦
      (ULift.up (eqv fun i ↦ (((e.hom.app n) s).obj i).as) : ULift.{u} (Fin m))) := by
    intro s₁ s₂ h
    apply ((CategoryTheory.isIso_iff_bijective (e.hom.app n)).1 inferInstance).1
    refine CategoryTheory.Functor.ext (fun i ↦ Discrete.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact congrFun (eqv.injective (ULift.up.inj h)) i
  exact small_of_injective hInj

/-- **Unconditional relative `P_Σ(C)` universal unit (`𝒦 = finiteDiscreteShapes`,
`𝒦' = smallShapes`; HTT Remark 5.5.8.16(3) / Corollary 5.3.6.10).**
For every `u`-small quasicategory `C : SSet.{u}` admitting finite coproducts, `P_Σ(C)`
(`productPreservingPresheaves C`) lies in `Cat_∞^{small}` (in universe `u + 1`) and
`productPreservingYoneda C` preserves finite-discrete-indexed colimits and induces a simplicial
geometric weak equivalence on every Kan mapping space into `D ∈ Cat_∞^{small}` inside
`Cat_∞^{finiteDiscreteShapes}`. -/
theorem productPreservingPresheaf_isUniversalUnit_catInfinityColimit
    (C : SSet.{u}) [C.Quasicategory]
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    (hCLift : AdmitsColimitsIndexedBy finiteDiscreteShapes.{u + 1}
      ((SSet.uliftFunctor.{u + 1, u}).obj C)) :
    let CLift : catInfinityColimitSimplicial.{u + 1} finiteDiscreteShapes.{u + 1} :=
      ⟨⟨(SSet.uliftFunctor.{u + 1, u}).obj C,
          (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance⟩,
        hCLift⟩
    let PSigmaC : catInfinityColimitSimplicial.{u + 1} smallShapes.{u, u + 1} :=
      ⟨⟨(productPreservingPresheaves C : SSet.{u + 1}), fullSubcategory_quasicategory _⟩,
        admitsColimitsIndexedBy_smallShapes_productPreservingPresheaves hC⟩
    ∃ (hjPres : PreservesColimitsIndexedBy finiteDiscreteShapes.{u + 1}
        (productPreservingYoneda C)),
      ∀ D : catInfinityColimitSimplicial.{u + 1} smallShapes.{u, u + 1},
        simplicialGeometricWeakEquivalences
          ((catInfinityColimitSimplicialInclusion
              (finiteDiscreteShapes_le_smallShapes.{u})).map PSigmaC D ≫
            eHomWhiskerRight SSet.{u + 2}
              (ForgetEnrichment.homOf SSet.{u + 2}
                (colimitPreservingPoint (𝒦 := finiteDiscreteShapes.{u + 1})
                  (C := CLift.1) (D := PSigmaC.1)
                  (productPreservingYoneda C) hjPres :
                  𝟙_ SSet.{u + 2} ⟶ (CLift ⟶[SSet.{u + 2}]
                    (catInfinityColimitSimplicialInclusion
                      (finiteDiscreteShapes_le_smallShapes.{u})).obj PSigmaC)))
              (ForgetEnrichment.of SSet.{u + 2}
                ((catInfinityColimitSimplicialInclusion
                  (finiteDiscreteShapes_le_smallShapes.{u})).obj D))) := by
  let CLift : catInfinityColimitSimplicial.{u + 1} finiteDiscreteShapes.{u + 1} :=
    ⟨⟨(SSet.uliftFunctor.{u + 1, u}).obj C,
        (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance⟩,
      hCLift⟩
  let PSigmaC : catInfinityColimitSimplicial.{u + 1} smallShapes.{u, u + 1} :=
    ⟨⟨(productPreservingPresheaves C : SSet.{u + 1}), fullSubcategory_quasicategory _⟩,
      admitsColimitsIndexedBy_smallShapes_productPreservingPresheaves hC⟩
  exact simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion
    (finiteDiscreteShapes_le_smallShapes.{u}) CLift PSigmaC (productPreservingYoneda C)
    (isFreeCocompletion_productPreservingYoneda_finiteDiscreteShapes hC)

end

end HigherToposTheory.CocompletionInclusionAdjoint
