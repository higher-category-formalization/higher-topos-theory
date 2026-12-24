module

import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Witnesses for HTT Remark 7.2.2.19 (low-degree nonabelian cohomological dimension)

Concrete positive, negative, and boundary witnesses exercising
`HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim`:

1. **Positive `∞`-topos witness (`spaces.{0}` at `n = 0`)**: `spaces.{0}` has homotopy dimension
   `≤ 0`, hence satisfies `HasStrongCohomologicalDimLE spaces.{0} t 0`,
   `HasTruncatedSectionProperty spaces.{0} t 0`, and `HasPointedEMVanishingLE spaces.{0} t 0` (and
   for every `n : ℕ` by monotonicity). In particular, all global sections of the degree-1
   Eilenberg-MacLane object `B(ℤ/2)` are homotopic (`H¹(𝒮; ℤ/2) = *`).
2. **Positive presheaf witness (`presheaves Δ[0]`)**: `presheaves (Δ[0] : SSet.{0})` has strong
   cohomological dimension `≤ 0`.
3. **Sharp degree boundary (`k = n = 0` vs `k > n` in `spaces.{0}`)**: the two-point discrete
   space `xBool` is a `0`-gerbe in `spaces.{0}`, so it admits a global section, yet it admits two
   distinct homotopy classes of global sections (`false` vs `true`), proving the strict bound
   `n < k` in `HasPointedEMVanishingLE` cannot be weakened to `n ≤ k`.
4. **Negative `∞`-topos witness at `n = 0` (`𝒮_{/B(ℤ/2)}`)**: in the slice `∞`-topos over
   `B(ℤ/2)`, the universal `ℤ/2`-torsor `pt ⟶ B(ℤ/2)` is `0`-connective and `1`-truncated yet
   admits no global section (`not_isIso_basepoint`). Hence `𝒮_{/B(ℤ/2)}` fails
   `HasTruncatedSectionProperty _ t 0`, `HasStrongCohomologicalDimLE _ t 0` (by generalized
   Theorem 7.2.2.29), and `HasHomotopyDimensionLE _ t 0`.
5. **Concrete Giraud [31] band and nonabelian `H¹` witnesses**:
   - Abelian vs. nonabelian degree-1 separation on `B A₅` for constant (trivial-action)
     coefficients: `H¹(B A₅; A) = *` for every constant abelian group `A` (instantiated concretely
     on `Multiplicative (ZMod 2)`), while `H¹(B A₅; A₅)` is nontrivial.
   - Positive vs. negative concrete `1`-gerbes: the split product extension
     `1 → S₃ → ℤ/2 × S₃ → ℤ/2 → 1` admits a section and a representable band (with nontrivial
     inner automorphisms in `S₃`), whereas the central extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`
     is a non-neutral `1`-gerbe with abelian band `ℤ/2` admitting no section.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.LowDegreeNonabelianCohomologyDim
  Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.Examples.ConnectiveMorphisms
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.LowDegreeNonabelianCohomologyDim

noncomputable section

/-! ### 1. Positive `∞`-topos witness: `spaces.{0}` at degree `n = 0` -/

/-- `spaces.{0}` has strong cohomological dimension `≤ 0`, the truncated section property at `0`,
and pointed Eilenberg-MacLane vanishing in all degrees `k > 0`. -/
example :
    HasStrongCohomologicalDimLE spaces.{0} (spaces.ofKan (KanCat.of pt)) 0 ∧
      HasTruncatedSectionProperty spaces.{0} (spaces.ofKan (KanCat.of pt)) 0 ∧
        HasPointedEMVanishingLE spaces.{0} (spaces.ofKan (KanCat.of pt)) 0 := by
  have hdim : HasHomotopyDimensionLE spaces.{0} (spaces.ofKan (KanCat.of pt)) 0 :=
    hasHomotopyDimensionLE_zero_spaces isFinal_pt
  have hstrong := hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE isFinal_pt hdim
  exact ⟨hstrong,
    (hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty isInfinityTopos_spaces
      isFinal_pt 0).1 hstrong,
    hstrong.hasPointedEMVanishingLE isInfinityTopos_spaces isFinal_pt⟩

/-- Instantiating `HasPointedEMVanishingLE` on `B(ℤ/2)` in degree `k = 1 > 0`: any two global
sections `1 ⟶ B(ℤ/2)` in `spaces.{0}` are homotopic. -/
example : Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
    HomotopyCategory.mk xB2) := by
  have hvan : HasPointedEMVanishingLE spaces.{0} (spaces.ofKan (KanCat.of pt)) 0 :=
    hasPointedEMVanishingLE_of_hasHomotopyDimensionLE isInfinityTopos_spaces isFinal_pt
      (hasHomotopyDimensionLE_zero_spaces isFinal_pt)
  exact hvan 1 (by decide) xB2 (spacesEdge basepoint) isEilenbergMacLaneObject_pointedB2

/-! ### 2. Positive presheaf witness: `presheaves Δ[0]` at degree `n = 0` -/

example :
    ∃ t : (presheaves (Δ[0] : SSet.{0})) _⦋0⦌,
      IsFinal (presheaves (Δ[0] : SSet.{0})) t ∧
        HasStrongCohomologicalDimLE (presheaves (Δ[0] : SSet.{0})) t 0 := by
  let : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  let : (presheaves (Δ[0] : SSet.{0})).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves (Δ[0] : SSet.{0})
  have hfinal0 : IsFinal (Δ[0] : SSet.{0}) (stdSimplex.obj₀Equiv.symm 0) :=
    fun _ f _ ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ f⟩
  have hdim : HasHomotopyDimensionLE (presheaves (Δ[0] : SSet.{0})) t 0 :=
    hasHomotopyDimensionLE_zero_presheaves ⟨_, hfinal0⟩ ht
  exact ⟨t, ht, hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE ht hdim⟩

/-! ### 3. Sharp degree boundary (`k = n = 0`): `xBool` in `spaces.{0}` -/

/-- The inclusion of `true` into the two-point discrete Kan complex `discBool`. -/
private def inrBool : pt ⟶ discBool :=
  SSet.const true

/-- `xBool` is a `0`-gerbe in `spaces.{0}`, admits a global section, yet has two distinct homotopy
classes of global sections (`false ≠ true`), showing `k > n` cannot be weakened to `k ≥ n`. -/
example :
    IsGerbe 0 xBool ∧
      Nonempty (Edge (spaces.ofKan (KanCat.of pt)) xBool) ∧
      ¬ Subsingleton (HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
        HomotopyCategory.mk xBool) := by
  have h0trunc : IsTruncatedObject 0 xBool := isTruncatedObject_ofKan_discreteKan Bool
  have h0conn : IsNConnectiveObject ((0 : WithTop ℕ) : WithBot (WithTop ℕ)) xBool := by
    refine (isNConnectiveObject_iff isFinal_pt (spacesEdge (toPt discBool))).2 ?_
    change IsNConnective 0 (spacesEdge (toPt discBool))
    rw [isNConnective_zero_iff, isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀]
    intro c
    induction c with
    | mk u =>
      exact ⟨SSet.π₀.mk false, by cases u; rfl⟩
  refine ⟨⟨h0trunc, h0conn⟩, ⟨spacesEdge inlBool⟩, fun hsub ↦ ?_⟩
  have heq : homMk (spacesEdge inlBool) = homMk (spacesEdge inrBool) := hsub.elim _ _
  have hπ₀ : spacesπ₀.map (homMk (spacesEdge inlBool)) =
      spacesπ₀.map (homMk (spacesEdge inrBool)) :=
    congrArg spacesπ₀.map heq
  rw [spacesπ₀_map_spacesEdge, spacesπ₀_map_spacesEdge] at hπ₀
  have hpt : SSet.mapπ₀ inlBool (SSet.π₀.mk PUnit.unit) =
      SSet.mapπ₀ inrBool (SSet.π₀.mk PUnit.unit) :=
    ConcreteCategory.congr_hom hπ₀ (SSet.π₀.mk PUnit.unit)
  have hlift := congrArg (SSet.π₀.lift (X := discBool) (fun b : Bool ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) hpt
  exact Bool.false_ne_true hlift

/-! ### 4. Negative `∞`-topos witness at `n = 0`: universal `ℤ/2`-torsor in `𝒮_{/B(ℤ/2)}` -/

/-- The slice `∞`-topos `𝒮_{/B(ℤ/2)}`. -/
private abbrev sliceB2 : SSet.{1} :=
  simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

/-- The final object `id_{B(ℤ/2)}` of `𝒮_{/B(ℤ/2)}`. -/
private abbrev finalSliceB2 : sliceB2 _⦋0⦌ :=
  overcategoryVertex (Edge.id xB2)

/-- The universal `ℤ/2`-torsor `pt ⟶ B(ℤ/2)` as an object of `𝒮_{/B(ℤ/2)}`. -/
private abbrev torsorB2 : sliceB2 _⦋0⦌ :=
  overcategoryVertex (spacesEdge basepoint)

/-- In the slice `∞`-topos `𝒮_{/B(ℤ/2)}`, the universal `ℤ/2`-torsor `pt ⟶ B(ℤ/2)` is
`0`-connective and `1`-truncated, yet admits no global section. Consequently, `𝒮_{/B(ℤ/2)}` fails
`HasTruncatedSectionProperty _ _ 0`, `HasStrongCohomologicalDimLE _ _ 0` (by generalized
HTT Theorem 7.2.2.29), and `HasHomotopyDimensionLE _ _ 0`. -/
example :
    letI : sliceB2.Quasicategory := quasicategory_simplicialOvercategory _
    IsInfinityTopos.{0, 1} sliceB2 ∧
      IsNConnectiveObject ((0 : WithTop ℕ) : WithBot (WithTop ℕ)) torsorB2 ∧
      IsTruncatedObject 1 torsorB2 ∧
      ¬ Nonempty (Edge finalSliceB2 torsorB2) ∧
      ¬ HasTruncatedSectionProperty sliceB2 finalSliceB2 0 ∧
      ¬ HasStrongCohomologicalDimLE sliceB2 finalSliceB2 0 ∧
      ¬ HasHomotopyDimensionLE sliceB2 finalSliceB2 0 := by
  let : sliceB2.Quasicategory := quasicategory_simplicialOvercategory _
  have htopos : IsInfinityTopos.{0, 1} sliceB2 :=
    isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xB2
  have ht : IsFinal sliceB2 finalSliceB2 := isFinal_overcategoryVertex_id xB2
  -- `basepoint : pt ⟶ B2` is `0`-connective (`isEffectiveEpimorphism_basepoint`) and `1`-truncated
  -- (`pt` and `B2` are both `1`-truncated).
  have hbase_conn : IsNConnective ((0 : WithTop ℕ) : WithBot (WithTop ℕ)) (spacesEdge basepoint) :=
    (isNConnective_zero_iff _).2 isEffectiveEpimorphism_basepoint
  have hpt_trunc1 : IsTruncatedObject 1 (spaces.ofKan (KanCat.of pt)) :=
    ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_pt).mono (by decide)
  have hB2_trunc1 : IsTruncatedObject 1 xB2 :=
    ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff (spacesEdge basepoint)).1
      isEilenbergMacLaneObject_pointedB2).2.1
  have hbase_trunc1 : IsTruncatedMorphism 1 (spacesEdge basepoint) :=
    (isTruncatedObject_source_iff_isTruncatedMorphism hB2_trunc1 (spacesEdge basepoint)).1 hpt_trunc1
  have htorsor_trunc1 : IsTruncatedObject 1 torsorB2 :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory 1 (spacesEdge basepoint)).1 hbase_trunc1
  have htorsor_conn : IsNConnectiveObject ((0 : WithTop ℕ) : WithBot (WithTop ℕ)) torsorB2 := by
    obtain ⟨e, he₁, he₀⟩ := ht.exists_hom torsorB2
    let f : Edge torsorB2 finalSliceB2 := Edge.mk e he₁ he₀
    rw [isNConnectiveObject_iff ht f,
      isNConnective_iff_map_sliceProjection _ isInfinityTopos_spaces.connectivityAmbient.exists_isInfinityColimit]
    have hIdIso : IsIso (homMk (overVertexEdgeStruct xB2 finalSliceB2)) := by
      refine isIso_homMk_of_edge_eq (Edge.id xB2) _
        (overVertexEdgeStruct_overcategoryVertex (Edge.id xB2)).symm ?_
      rw [HomotopyCategory.homMk_id]
      infer_instance
    have hsq : homMk (f.map (simplicialOvercategoryProjection _)) ≫
        homMk (overVertexEdgeStruct xB2 finalSliceB2) =
        homMk (overVertexEdgeStruct xB2 torsorB2) :=
      overEdge_comp_homMk xB2 f
    exact (isNConnective_iff_of_commSq (Iso.refl _)
      (asIso (homMk (overVertexEdgeStruct xB2 finalSliceB2)))
      (by simpa using hsq) 0).2
        ((isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex _) 0).2 hbase_conn)
  have hnosec : ¬ Nonempty (Edge finalSliceB2 torsorB2) := by
    rw [nonempty_edge_overcategoryVertex_iff_section]
    rintro ⟨s, hs⟩
    obtain ⟨htermPt⟩ := isTerminal_mk isFinal_pt
    have hiso : IsIso (homMk (spacesEdge basepoint)) :=
      ⟨s, htermPt.hom_ext _ _, hs⟩
    exact not_isIso_basepoint hiso
  have hnotTruncSec : ¬ HasTruncatedSectionProperty sliceB2 finalSliceB2 0 :=
    fun h ↦ hnosec (h torsorB2 htorsor_conn ⟨1, htorsor_trunc1⟩)
  have hnotStrong : ¬ HasStrongCohomologicalDimLE sliceB2 finalSliceB2 0 :=
    fun h ↦ hnotTruncSec
      ((hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty htopos ht 0).1 h)
  have hnotHDim : ¬ HasHomotopyDimensionLE sliceB2 finalSliceB2 0 :=
    fun h ↦ hnotStrong (hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE ht h)
  exact ⟨htopos, htorsor_conn, htorsor_trunc1, hnosec, hnotTruncSec, hnotStrong, hnotHDim⟩

/-! ### 5. Concrete Giraud [31] band, `1`-gerbe, and nonabelian `H¹` witnesses -/

/-- Abelian vs. nonabelian `H¹` separation on `B A₅` for constant (trivial-action) coefficients:
degree-1 cohomology with constant abelian coefficients `ℤ/2` is trivial, whereas nonabelian
`H¹(B A₅; A₅)` is nontrivial. -/
example :
    Subsingleton (NonabelianH1 (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))) ∧
      ¬ Subsingleton (NonabelianH1 (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5))) :=
  ⟨subsingleton_nonabelianH1_alternatingFive_of_commGroup (Multiplicative (ZMod 2)),
    not_subsingleton_nonabelianH1_alternatingFive_self⟩

/-- Inner automorphisms are nontrivial for `S₃` and trivial for `ℤ/2`. -/
example :
    (∃ g : Equiv.Perm (Fin 3), MulAut.conj g ≠ 1) ∧
      (∀ a : Multiplicative (ZMod 2), MulAut.conj a = 1) :=
  ⟨exists_conj_ne_one_permFin3, conj_eq_one_of_commGroup⟩

/-- Split product extension `1 → S₃ → ℤ/2 × S₃ → ℤ/2 → 1`: positive witness of a neutral `1`-gerbe
with nonabelian fiber group `S₃`, admitting a global section and a representable band. -/
private def splitProductS3Extension :
    GroupExtension (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3))
      (Multiplicative (ZMod 2) × Equiv.Perm (Fin 3)) where
  incl := MonoidHom.inr (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3))
  proj := MonoidHom.fst (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3))
  incl_injective := fun _ _ h ↦ congrArg Prod.snd h
  proj_surjective := fun γ ↦ ⟨(γ, 1), rfl⟩
  exact := fun ⟨_, g⟩ ↦ ⟨fun h ↦ ⟨g, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.fst h).symm⟩

/-- Contrast between neutral (split) and non-neutral (non-split) concrete `1`-gerbes over
`B(ℤ/2)`: `splitProductS3Extension` has a section and representable band, while
`zmodTwoFourExtension` admits no section. -/
example :
    splitProductS3Extension.HasSection ∧
      splitProductS3Extension.band.IsRepresentable ∧
      ¬ zmodTwoFourExtension.HasSection := by
  have hsec : splitProductS3Extension.HasSection :=
    ⟨MonoidHom.inl (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)), by ext _; rfl⟩
  exact ⟨hsec, hsec.band_isRepresentable, zmodTwoFourExtension_not_hasSection⟩

end

end HigherToposTheory.Examples.LowDegreeNonabelianCohomologyDim
