module

public import HigherToposTheory.Chapter2.TruncatedKanCubeExtensions
import HigherToposTheory.Chapter1.GridSimplexComparison
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.LabeledResolutionApproximation
import all HigherToposTheory.Chapter1.LabeledResolutionRepresentables
import HigherToposTheory.Chapter1.RelativeKanHomotopy
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout

/-!
# Truncation and strict simplex boundary extensions

A truncated Kan complex fills high-dimensional simplex boundaries by
transporting the corresponding cubical boundary extensions. Conversely, a
prescribed positive-dimensional based cube has a finite simplicial
representative. After transporting to a simplex with constant boundary,
a filler one dimension higher gives a contraction along the cone prism.
This is a boundary criterion for the Kan complexes in HTT Corollary 2.3.4.19.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet Simplicial
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RealizedGrid
open scoped Simplicial Topology unitInterval SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- A high-dimensional standard simplex boundary in a truncated Kan complex
extends, with exactly the prescribed restriction. -/
theorem IsHomotopyTruncated.exists_simplex_extension {K : SSet.{u}} [K.KanComplex]
    {k : ℤ} (h : IsHomotopyTruncated k K) (m : ℕ) (hm : k + 1 < (m : ℤ))
    (a : (∂Δ[m] : SSet.{u}) ⟶ K) :
    ∃ b : (Δ[m] : SSet.{u}) ⟶ K, (boundary m).ι ≫ b = a := by
  let P := (Δ[0] : SSet.{u})
  let p := stdSimplex.isTerminalObj₀.from K
  let : P.KanComplex := kanComplex_standardPoint
  let : Fibration p := (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  have hcube : HasLiftingProperty (simplicialCubeBoundary m).ι p := by
    constructor
    intro f g sq
    obtain ⟨b, hb⟩ := h.exists_simplicialCube_extension m (by omega) f
    exact ⟨⟨b, hb, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hl := hasLiftingProperty_of_kanClass_pair (boundary m).ι (simplicialCubeBoundary m).ι p
    (simplicialCubeBoundaryToSimplexBoundary m) (simplicialCubeToSimplex m)
    (simplicialCubeBoundaryToSimplexBoundary_ι m).symm
    (simplicialCubeBoundaryToSimplexBoundary_isIso_kanClass m)
    (simplicialCubeToSimplex_isIso_kanClass m) hcube
  let sq : CommSq a (boundary m).ι p (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

private def conePrismOrderHom (m : ℕ) : Fin (m + 1) × Fin 2 →o Fin (m + 2) where
  toFun x := if x.2 = 0 then 0 else x.1.succ
  monotone' := by
    intro a b hab
    by_cases ha : a.2 = 0
    · simp [ha]
    · have hb : b.2 ≠ 0 := fun hb ↦ ha (Fin.le_zero_iff.mp (hb ▸ hab.2))
      simp only [ha, hb, ite_false, Fin.succ_le_succ_iff]
      exact hab.1

private def conePrism (m : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1] where
  app := fun ⟨⟨_⟩⟩ ↦ ↾fun x ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk ((conePrismOrderHom m).comp (prodStdSimplex.objEquiv x)))
  naturality := by
    rintro ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ⟨g⟩
    ext x i
    rfl

private theorem conePrism_app {m n : ℕ} (x : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌)
    (j : Fin (n + 1)) :
    ((conePrism m).app _ x) j = if x.2 j = 0 then 0 else (x.1 j).succ := rfl

private theorem conePrism_top (m : ℕ) :
    (ι₁ : (Δ[m] : SSet.{u}) ⟶ _) ≫ conePrism m = stdSimplex.δ 0 := by
  apply NatTrans.ext
  funext q
  obtain ⟨⟨n⟩⟩ := q
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro i
  change ((conePrism m).app _ (ι₁.app _ x)) i = _
  rw [conePrism_app (ι₁.app (op ⦋n⦌) x)]
  change (if (1 : Fin 2) = 0 then 0 else (x i).succ) = (Fin.succAbove 0 (x i))
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), Fin.succAbove_zero]

private theorem conePrism_bottom_range (m : ℕ) :
    Subcomplex.range ((ι₀ : (Δ[m] : SSet.{u}) ⟶ _) ≫ conePrism m) ≤ horn (m + 1) 0 := by
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  refine (mem_horn_iff_notMem_range _ _).2 ⟨1, by simp, ?_⟩
  rintro ⟨j, hj⟩
  change ((conePrism m).app _ (ι₀.app _ x)) j = _ at hj
  rw [conePrism_app (ι₀.app (op ⦋n⦌) x)] at hj
  change (if (0 : Fin 2) = 0 then 0 else (x j).succ) = 1 at hj
  exact (by simp : (0 : Fin (m + 2)) ≠ 1) hj

private theorem conePrism_boundary_range (m : ℕ) :
    Subcomplex.range (((boundary.{u} m).ι ▷ Δ[1]) ≫ conePrism m) ≤ horn (m + 1) 0 := by
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.1.val).1 x.1.prop
  refine (mem_horn_iff_notMem_range _ _).2 ⟨i.succ, Fin.succ_ne_zero _, ?_⟩
  rintro ⟨j, hj⟩
  change ((conePrism m).app _ (((boundary m).ι ▷ Δ[1]).app _ x)) j = _ at hj
  rw [conePrism_app] at hj
  split_ifs at hj
  · exact (Fin.succ_ne_zero _ hj.symm).elim
  · exact hi ⟨j, Fin.succ_inj.mp hj⟩

private theorem exists_simplex_with_const_horn {K : SSet.{u}} {m : ℕ}
    (hfill : ∀ a : (∂Δ[m + 1] : SSet.{u}) ⟶ K,
      ∃ b : (Δ[m + 1] : SSet.{u}) ⟶ K, (boundary (m + 1)).ι ≫ b = a)
    (v : K _⦋0⦌) (f : (Δ[m] : SSet.{u}) ⟶ K) (hf : (boundary m).ι ≫ f = SSet.const v) :
    ∃ g : (Δ[m + 1] : SSet.{u}) ⟶ K,
      stdSimplex.δ 0 ≫ g = f ∧ (horn (m + 1) 0).ι ≫ g = SSet.const v := by
  let p := prefixPointJoinBoundary_isPushout.{u} m
  let f₀ : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ⟶ K := SSet.const v
  have hw : simplicialJoinInr (Δ[0] : SSet.{u}) (∂Δ[m] : SSet.{u}) ≫ f₀ =
      (boundary m).ι ≫ f := by
    rw [hf]
    exact SSet.comp_const _ _
  let b := p.desc f₀ f hw
  obtain ⟨g, hg⟩ := hfill b
  refine ⟨g, ?_, ?_⟩
  · rw [← SSet.boundary.ι_ι, Category.assoc, hg]
    exact p.inr_desc _ _ _
  · apply (cancel_epi (prefixPointJoinBoundaryIso.{u} m).hom).1
    rw [← Category.assoc, prefixPointJoinBoundaryIso_hom_ι,
      ← prefixPointJoinBoundaryToBoundary_ι, Category.assoc, hg]
    exact (p.inl_desc _ _ _).trans (SSet.comp_const _ _).symm

/-- A filler with all faces except the first fixed at a vertex contracts
the first face by restricting along the cone prism. -/
private theorem exists_cone_cylinder {K : SSet.{u}} {m : ℕ}
    (hfill : ∀ a : (∂Δ[m + 1] : SSet.{u}) ⟶ K,
      ∃ b : (Δ[m + 1] : SSet.{u}) ⟶ K, (boundary (m + 1)).ι ≫ b = a)
    (v : K _⦋0⦌) (f : (Δ[m] : SSet.{u}) ⟶ K) (hf : (boundary m).ι ≫ f = SSet.const v) :
    ∃ H : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ K,
      ι₀ ≫ H = SSet.const v ∧ ι₁ ≫ H = f ∧ ((boundary m).ι ▷ Δ[1]) ≫ H = SSet.const v := by
  obtain ⟨g, hface, hhorn⟩ := exists_simplex_with_const_horn hfill v f hf
  have comp_const {A : SSet.{u}} (p : A ⟶ Δ[m + 1])
      (hp : Subcomplex.range p ≤ horn (m + 1) 0) : p ≫ g = SSet.const v := by
    rw [← Subcomplex.lift_ι p hp, Category.assoc, hhorn, SSet.comp_const]
  refine ⟨conePrism m ≫ g, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    exact comp_const _ (conePrism_bottom_range m)
  · rw [← Category.assoc, conePrism_top, hface]
  · rw [← Category.assoc]
    exact comp_const _ (conePrism_boundary_range m)

private theorem null_of_simplex_boundary_extensions {K : SSet.{u}} [K.KanComplex]
    (m : ℕ) (v : K _⦋0⦌)
    (hfill : ∀ a : (∂Δ[m + 1] : SSet.{u}) ⟶ K,
      ∃ b : (Δ[m + 1] : SSet.{u}) ⟶ K, (boundary (m + 1)).ι ≫ b = a)
    (q : GenLoop (Fin m) |K| (realizedVertex v)) : GenLoop.Homotopic q GenLoop.const := by
  obtain ⟨n, a, r, hb, hr, hqr⟩ := exists_simplicialRepresentative_const_boundary v m q
  let i := (gridBoundary n m).ι
  let t := gridToSimplex.{u} n m
  let s := gridBoundaryToSimplexBoundary.{u} n m
  have w : i ≫ t = s ≫ (boundary m).ι := (gridBoundaryToSimplexBoundary_ι n m).symm
  have ha : i ≫ a = s ≫ SSet.const v := by simpa using hb
  obtain ⟨f, hf, ⟨H⟩⟩ := exists_realizedHomotopyRel_of_kanClass_pair
    i (boundary m).ι s t w (gridBoundaryToSimplexBoundary_isIso_kanClass n m)
    (gridToSimplex_isIso_kanClass n m) (SSet.const v) a ha
  obtain ⟨P, hP₀, hP₁, hPside⟩ := exists_cone_cylinder hfill v f hf
  let L : SSet.Homotopy (t ≫ SSet.const v) (t ≫ f) :=
    { h := (t ▷ Δ[1]) ≫ P
      h₀ := by
        rw [ι₀_comp_assoc, hP₀]
        rfl
      h₁ := by
        rw [ι₁_comp_assoc, hP₁]
        rfl
      rel := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩
        exact x.property.elim }
  have hL :
      (i ▷ Δ[1]) ≫ L.h = fst _ _ ≫ i ≫ t ≫ SSet.const v := by
    change (i ▷ Δ[1]) ≫ (t ▷ Δ[1]) ≫ P = _
    rw [← Category.assoc, ← comp_whiskerRight, w, comp_whiskerRight, Category.assoc, hPside]
    simp
  let G := (realizeHomotopyRelative i L hL).trans H
  let F : C(I × I^(Fin m), |K|) :=
    G.toHomotopy.toContinuousMap.comp ((Homeomorph.refl I).prodCongr (cubicalHomeomorph n m).symm)
  have hF (time : I) (z : I^(Fin m)) : F (time, z) = G (time, (cubicalHomeomorph n m).symm z) := rfl
  apply hqr.trans
  apply GenLoop.Homotopic.symm
  refine ⟨⟨⟨F, ?_, ?_⟩, ?_⟩⟩
  · intro z
    change F (0, z) = realizedVertex v
    rw [hF, G.apply_zero, SSet.comp_const]
    exact DFunLike.congr_fun (LabeledSimplicialResolution.realizedConstant v) _
  · intro z
    change F (1, z) = r z
    rw [hF, G.apply_one]
    simpa only [Homeomorph.apply_symm_apply] using hr ((cubicalHomeomorph n m).symm z)
  · intro time z hz
    change F (time, z) = realizedVertex v
    have hz' : (cubicalHomeomorph n m).symm z ∈ Set.range (toTop.map i) := by
      change (cubicalHomeomorph n m).symm z ∈ Set.range (toTop.map (gridBoundary n m).ι)
      rwa [range_realization_gridBoundary, Set.mem_preimage, Homeomorph.apply_symm_apply]
    rw [hF, G.eq_fst time hz', SSet.comp_const]
    exact DFunLike.congr_fun (LabeledSimplicialResolution.realizedConstant v) _

private theorem subsingleton_homotopyGroup_of_boundary_extensions {K : SSet.{u}} [K.KanComplex]
    (d : ℕ) (x : |K|)
    (hfill : ∀ a : (∂Δ[d + 1] : SSet.{u}) ⟶ K,
      ∃ b : (Δ[d + 1] : SSet.{u}) ⟶ K, (boundary (d + 1)).ι ≫ b = a) :
    Subsingleton (π_ d |K| x) := by
  let e := realizationComponentEquiv K
  obtain ⟨v, hv⟩ := π₀.mk_surjective (e.symm (ZerothHomotopy.mk x))
  have hvx := congrArg e hv
  change realizationComponentEquiv K (π₀.mk v) = e (e.symm (ZerothHomotopy.mk x)) at hvx
  rw [realizationComponentEquiv_mk, Equiv.apply_symm_apply] at hvx
  have hpath : Joined (realizedVertex v) x := Quotient.exact hvx
  apply (homotopyGroupEquivOfPath (N := Fin d) hpath.somePath).subsingleton_congr.mp
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b (fun q r ↦ Quotient.sound ?_)
  exact (null_of_simplex_boundary_extensions d v hfill q).trans
    (null_of_simplex_boundary_extensions d v hfill r).symm

private theorem components_subsingleton_of_boundary_extensions {K : SSet.{u}} [K.KanComplex]
    (hfill : ∀ a : (∂Δ[1] : SSet.{u}) ⟶ K,
      ∃ b : (Δ[1] : SSet.{u}) ⟶ K, (boundary 1).ι ≫ b = a) :
    Subsingleton (ZerothHomotopy |K|) := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  have := subsingleton_homotopyGroup_of_boundary_extensions 0 x hfill
  let : Subsingleton (ZerothHomotopy |K|) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := |K|) (x := x)).symm.subsingleton
  exact Subsingleton.elim _ _

private theorem weaklyContractible_of_all_boundary_extensions {K : SSet.{u}} [K.KanComplex]
    (hfill : ∀ m : ℕ, ∀ a : (∂Δ[m] : SSet.{u}) ⟶ K,
      ∃ b : (Δ[m] : SSet.{u}) ⟶ K, (boundary m).ι ≫ b = a) :
    IsWeaklyContractible K := by
  let p : K ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from K
  -- Filling every boundary, including the empty boundary, gives a trivial fibration to the point.
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    constructor
    intro a b _
    obtain ⟨l, hl⟩ := hfill m a
    exact ⟨⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  change simplicialGeometricWeakEquivalences p
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms p hp)

/-- A Kan complex is `k`-truncated precisely when every standard boundary
in dimension `m > k + 1` has a strict extension. The contractible convention
for `k ≤ -2` includes existence of a vertex. -/
theorem isHomotopyTruncated_iff_exists_simplex_extension {K : SSet.{u}} [K.KanComplex] (k : ℤ) :
    IsHomotopyTruncated k K ↔
      ∀ (m : ℕ), k + 1 < (m : ℤ) → ∀ a : (∂Δ[m] : SSet.{u}) ⟶ K,
        ∃ b : (Δ[m] : SSet.{u}) ⟶ K, (boundary m).ι ≫ b = a := by
  refine ⟨fun h ↦ h.exists_simplex_extension, fun h ↦ ?_⟩
  by_cases hk : k ≤ -2
  · rw [IsHomotopyTruncated, ite_eq_left hk]
    exact weaklyContractible_of_all_boundary_extensions (fun m ↦ h m (by omega))
  · rw [IsHomotopyTruncated, ite_eq_right hk]
    exact ⟨fun hn ↦ components_subsingleton_of_boundary_extensions (h 1 (by omega)),
      fun d hd x ↦ subsingleton_homotopyGroup_of_boundary_extensions (d + 1) x (h (d + 2) (by omega))⟩

end HigherToposTheory
