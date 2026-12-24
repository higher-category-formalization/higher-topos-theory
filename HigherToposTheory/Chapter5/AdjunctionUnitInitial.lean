module

public import HigherToposTheory.Chapter5.FixedSourceComma
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection

/-!
# The unit of an adjunction as a family of initial objects

For an adjunction `f ⊣ g` between ∞-categories `C` and `D`, in the sense of HTT Definition 5.2.2.1,
we choose a unit `η : id_C ⟶ g ∘ f` as an actual map `C × Δ¹ ⟶ C`, and prove that for every object
`c` of `C` the pair `(f(c), η_c)` is an initial object of `D ×_C C^{c/}`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex isInitial_iff_boundary)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open CartesianIntervalCorrespondence IntervalCorrespondence

private abbrev color (K : SSet.{u}) (i : Fin 2) : K ⟶ (Δ[1] : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- On the final colour of a cylinder the second coordinate is constant. -/
private theorem colored_prism (K : SSet.{u}) :
    (colored (prism K)).ι ≫ fst K _ ≫ SSet.ι₁ = (colored (prism K)).ι := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, SSet.ι₁_fst, Category.comp_id]
  · simp only [Category.assoc, SSet.ι₁_snd, SSet.comp_const]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    have hx : x.val.2 ∈ (stdSimplex.face {1}).obj (op ⦋n⦌) := x.property
    exact (Finset.mem_singleton.mp ((stdSimplex.mem_face_iff {1} x.val.2).mp hx j)).symm

private def endpointOver (K : SSet.{u}) : Over.mk (color K 1) ⟶ prism K :=
  Over.homMk SSet.ι₁ (SSet.ι₁_snd K)

private theorem colored_color_one (K : SSet.{u}) : colored (Over.mk (color K 1)) = ⊤ := by
  ext ⟨⟨n⟩⟩ z
  change (color K 1).app (op ⦋n⦌) z ∈ (stdSimplex.face {1}).obj (op ⦋n⦌) ↔ True
  rw [stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton, iff_true]
  exact fun _ ↦ rfl

private theorem epi_coloredMap_endpointOver (K : SSet.{u}) : Epi (coloredMap (endpointOver K)) := by
  let s : (colored (prism K) : SSet.{u}) ⟶ (colored (Over.mk (color K 1)) : SSet.{u}) :=
    Subcomplex.lift ((colored (prism K)).ι ≫ fst K _) (by rw [colored_color_one]; exact le_top)
  have hs : s ≫ coloredMap (endpointOver K) = 𝟙 _ := by
    apply (cancel_mono (colored (prism K)).ι).1
    rw [Category.assoc, coloredMap_ι, Category.id_comp]
    refine Eq.trans ?_ (colored_prism K)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ SSet.ι₁) (Subcomplex.lift_ι _ _)).trans ?_
    exact Category.assoc _ _ _
  have : IsSplitEpi (coloredMap (endpointOver K)) := ⟨⟨s, hs⟩⟩
  infer_instance

variable {C D : SSet.{u}} (g : D ⟶ C)

/-- A map from a cylinder to the correspondence over the interval is determined by its source
coordinate and its final end. -/
private theorem prism_hom_ext {K : SSet.{u}} {a b : K ⊗ Δ[1] ⟶ (correspondence g).total}
    (ha : a ≫ (correspondence g).projection = snd _ _)
    (hb : b ≫ (correspondence g).projection = snd _ _)
    (h : a ≫ sourceCoordinate g = b ≫ sourceCoordinate g) (h₁ : SSet.ι₁ ≫ a = SSet.ι₁ ≫ b) :
    a = b := by
  let a' : prism K ⟶ totalOver g := Over.homMk a ha
  let b' : prism K ⟶ totalOver g := Over.homMk b hb
  have hab : a' = b' := by
    apply probeEquiv_ext g
    · rw [probeEquiv_base_eq_comp_sourceCoordinate, probeEquiv_base_eq_comp_sourceCoordinate]
      exact h
    · have he : endpointOver K ≫ a' = endpointOver K ≫ b' := Over.OverMorphism.ext h₁
      have hl := congrArg (fun z ↦ (probeEquiv g _ z).label) he
      rw [probeEquiv_precomp_label, probeEquiv_precomp_label] at hl
      have := epi_coloredMap_endpointOver K
      exact (cancel_epi _).1 hl
  exact congrArg Over.Hom.left hab

/-- A map to the correspondence over the initial vertex is determined by its source coordinate. -/
private theorem source_hom_ext {K : SSet.{u}} {a b : K ⟶ (correspondence g).total}
    (ha : a ≫ (correspondence g).projection = color K 0)
    (hb : b ≫ (correspondence g).projection = color K 0)
    (h : a ≫ sourceCoordinate g = b ≫ sourceCoordinate g) : a = b := by
  let a' : Over.mk (color K 0) ⟶ totalOver g := Over.homMk a ha
  let b' : Over.mk (color K 0) ⟶ totalOver g := Over.homMk b hb
  have hab : a' = b' := by
    apply probeEquiv_ext g
    · rw [probeEquiv_base_eq_comp_sourceCoordinate, probeEquiv_base_eq_comp_sourceCoordinate]
      exact h
    · exact ((colored_zero K).symm ▸ SSet.Subcomplex.isInitialBot (X := K)).hom_ext _ _
  exact congrArg Over.Hom.left hab

private theorem sourceInclusion_over' (M : IntervalCorrespondence C D) :
    M.sourceInclusion ≫ M.projection = color C 0 := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  congr 1

/-- A homotopy in `C` whose final end factors through `g` lifts to the correspondence. -/
private theorem exists_prism {K : SSet.{u}} (t : K ⟶ D) (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (h₁ : SSet.ι₁ ≫ h = t ≫ g) :
    ∃ H : K ⊗ Δ[1] ⟶ (correspondence g).total,
      H ≫ (correspondence g).projection = snd _ _ ∧ H ≫ sourceCoordinate g = h ∧
      SSet.ι₀ ≫ H = (SSet.ι₀ ≫ h) ≫ (correspondence g).sourceInclusion ∧
      SSet.ι₁ ≫ H = t ≫ (correspondence g).targetInclusion := by
  let P : Probe g (prism K) := ⟨h, (colored (prism K)).ι ≫ fst K _ ≫ t, by
    rw [Category.assoc, Category.assoc, ← h₁]
    refine (congrArg (· ≫ h) (colored_prism K)).symm.trans ?_
    simp only [Category.assoc]⟩
  let b := (probeEquiv g _).symm P
  have hb : probeEquiv g _ b = P := Equiv.apply_symm_apply _ _
  obtain ⟨H, hH⟩ : ∃ H : K ⊗ Δ[1] ⟶ (correspondence g).total, H = b.left := ⟨b.left, rfl⟩
  have hbs : H ≫ sourceCoordinate g = h := by
    rw [hH]
    exact (probeEquiv_base_eq_comp_sourceCoordinate g b).symm.trans (by rw [hb])
  have hbo : H ≫ (correspondence g).projection = snd _ _ := by
    rw [hH]
    exact Over.w b
  refine ⟨H, hbo, hbs, ?_, ?_⟩
  · apply source_hom_ext g
    · rw [Category.assoc, hbo, SSet.ι₀_snd]
    · rw [Category.assoc, sourceInclusion_over', SSet.comp_const]
    · rw [Category.assoc, hbs, Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id]
  · let k : prism K ⟶ prism D :=
      Over.homMk (t ▷ Δ[1]) (CartesianMonoidalCategory.whiskerRight_snd _ _)
    have he : endpointOver K ≫ b = endpointOver K ≫ k ≫ cylinderOver g := by
      apply probeEquiv_ext g
      · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, hb, probeEquiv_precomp_base,
          cylinderOver_base]
        refine h₁.trans ?_
        change _ = SSet.ι₁ ≫ t ▷ Δ[1] ≫ fst D _ ≫ g
        rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, SSet.ι₁_fst_assoc]
      · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, hb, probeEquiv_precomp_label,
          cylinderOver_label]
        refine congrArg (coloredMap (endpointOver K) ≫ ·) ?_
        change (colored (prism K)).ι ≫ fst K _ ≫ t =
          coloredMap k ≫ (colored (prism D)).ι ≫ fst D _
        rw [coloredMap_ι_assoc]
        exact congrArg (_ ≫ ·) (CartesianMonoidalCategory.whiskerRight_fst t _).symm
    have hG : SSet.ι₁ ≫ (associatedRightCylinder g).hom = (correspondence g).targetInclusion :=
      (associatedRightCylinder g).atTarget
    rw [hH, ← hG]
    exact (congrArg Over.Hom.left he).trans (SSet.ι₁_comp_assoc t (associatedRightCylinder g).hom)

private theorem mono_targetInclusion : Mono (correspondence g).targetInclusion := by
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro a b _
    apply stdSimplex.ext
    intro k
    exact Subsingleton.elim (α := Fin 1) _ _
  infer_instance

private theorem exists_target {K : SSet.{u}} (a : K ⟶ (correspondence g).total)
    (ha : a ≫ (correspondence g).projection = color K 1) :
    ∃ t : K ⟶ D, t ≫ (correspondence g).targetInclusion = a := by
  let z : K ⟶ correspondenceFiber (correspondence g).projection 1 :=
    pullback.lift a (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by rw [ha, SSet.comp_const])
  refine ⟨z ≫ inv (correspondence g).target, ?_⟩
  rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]

/-- **The unit of an adjunction.** If `f ⊣ g`, there is a natural transformation
`η : id_C ⟶ g ∘ f` such that for every object `c` of `C` the pair `(f(c), η_c)` is an initial object
of the ∞-category `D ×_C C^{c/}`. -/
theorem IsQuasicategoryLeftAdjoint.exists_unit_isInitial [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (hfg : IsQuasicategoryLeftAdjoint f g) :
    ∃ (η : C ⊗ (Δ[1] : SSet.{u}) ⟶ C) (_ : SSet.ι₀ ≫ η = 𝟙 C) (h₁ : SSet.ι₁ ≫ η = f ≫ g),
      ∀ c : (Δ[0] : SSet.{u}) ⟶ C, IsInitial (fixedSourceComma (SSet.yonedaEquiv c) g)
        (SSet.yonedaEquiv (fixedSourceCommaLift (c ≫ f) (c ▷ Δ[1] ≫ η)
          (by rw [SSet.ι₀_comp_assoc, ‹SSet.ι₀ ≫ η = 𝟙 C›, Category.comp_id,
            ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply])
          (by rw [SSet.ι₁_comp_assoc, h₁, Category.assoc]))) := by
  obtain ⟨F, hF⟩ := (isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence f g).1 hfg
  have hF₀ : SSet.ι₀ ≫ F.hom = (correspondence g).sourceInclusion := F.atSource
  have hF₁ : SSet.ι₁ ≫ F.hom = f ≫ (correspondence g).targetInclusion := F.atTarget
  have h₀ : SSet.ι₀ ≫ F.hom ≫ sourceCoordinate g = 𝟙 C := by
    rw [← Category.assoc, hF₀, sourceInclusion_sourceCoordinate]
  have h₁ : SSet.ι₁ ≫ F.hom ≫ sourceCoordinate g = f ≫ g := by
    rw [← Category.assoc, hF₁, Category.assoc, targetInclusion_sourceCoordinate]
  refine ⟨F.hom ≫ sourceCoordinate g, h₀, h₁, fun c ↦ ?_⟩
  have : InnerFibration (correspondence g).projection :=
    (isCartesianFibration_correspondence g).innerFibration
  apply isInitial_iff_boundary.2
  intro n a ha
  let A := fixedSourceCommaEquiv (SSet.yonedaEquiv c) g _ a
  obtain ⟨H, hHo, hHs, hH₀, hH₁⟩ := exists_prism g A.val.1 A.val.2 A.property.2
  have hc₀ : (SSet.const (SSet.yonedaEquiv c) : (Δ[0] : SSet.{u}) ⟶ C) = c := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  -- the vertical edge at the first vertex is the coCartesian edge of `F`
  let v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryFirstVertex n)
  have hv : v ≫ a = fixedSourceCommaLift (c ≫ f) (c ▷ Δ[1] ≫ F.hom ≫ sourceCoordinate g)
      (by rw [SSet.ι₀_comp_assoc, h₀, Category.comp_id, hc₀])
      (by rw [SSet.ι₁_comp_assoc, h₁, Category.assoc]) := by
    apply SSet.yonedaEquiv.injective
    rw [← ha, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hv' := congrArg (fun z ↦ (fixedSourceCommaEquiv _ g _ z).val) hv
  rw [fixedSourceCommaEquiv_precomp, fixedSourceCommaEquiv_lift] at hv'
  have hvH : v ▷ Δ[1] ≫ H = c ▷ Δ[1] ≫ F.hom := by
    apply prism_hom_ext g
    · rw [Category.assoc, hHo, CartesianMonoidalCategory.whiskerRight_snd]
    · rw [Category.assoc, F.over, CartesianMonoidalCategory.whiskerRight_snd]
    · rw [Category.assoc, hHs, Category.assoc]
      exact congrArg Prod.snd hv'
    · rw [SSet.ι₁_comp_assoc, hH₁, SSet.ι₁_comp_assoc, hF₁]
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      exact congrArg (· ≫ (correspondence g).targetInclusion) (congrArg Prod.fst hv')
  obtain ⟨E, hE, hE₀, hEo⟩ := exists_prismExtension (p := (correspondence g).projection) H
    (SSet.const (SSet.yonedaEquiv c) ≫ (correspondence g).sourceInclusion) (snd _ _)
    (by
      rw [hH₀, A.property.1]
      exact (congrArg (· ≫ (correspondence g).sourceInclusion) (SSet.comp_const _ _)).symm.trans
        (Category.assoc _ _ _))
    (by rw [hHo, CartesianMonoidalCategory.whiskerRight_snd])
    (by rw [Category.assoc, sourceInclusion_over', SSet.comp_const, SSet.ι₀_snd])
    (by
      intro top sq htop
      refine (isPCocartesianEdge_iff_hasLift_initialPrism _
        (intervalEdge (SSet.yonedaEquiv c) ≫ F.hom)).1 ?_ n sq ?_
      · exact (isPCocartesianEdge_iff_shared _ _).2 ((isCocartesianEdge_iff_shared _ _).1 (hF _))
      · have hV : initialPrismVerticalEdge.{u} n =
            intervalEdge (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) ≫ v ▷ Δ[1] ≫
              Subcomplex.unionProd.ι₂ _ _ := by
          apply (cancel_mono (initialPrism (n + 1)).ι).1
          rw [initialPrismVerticalEdge_ι]
          rfl
        refine (congrArg (· ≫ top) hV).trans ?_
        have h₂ : intervalEdge (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) ≫
            v ▷ Δ[1] ≫ Subcomplex.unionProd.ι₂ _ _ ≫ top = _ :=
          congrArg (fun z ↦ intervalEdge (stdSimplex.obj₀Equiv.symm 0) ≫ v ▷ Δ[1] ≫ z) htop
        refine ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans (h₂.trans ?_)
        rw [hvH, ← Category.assoc]
        refine congrArg (· ≫ F.hom) ?_
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
            CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
          exact (congrArg (SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ ·) hc₀).symm.trans
            (SSet.comp_const _ _)
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd])
  obtain ⟨t, ht⟩ := exists_target g (SSet.ι₁ ≫ E) (by rw [Category.assoc, hEo, SSet.ι₁_snd])
  refine ⟨fixedSourceCommaLift t (E ≫ sourceCoordinate g) ?_ ?_, ?_⟩
  · rw [← Category.assoc, hE₀, Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id]
  · rw [← Category.assoc, ← ht, Category.assoc, targetInclusion_sourceCoordinate]
  · apply fixedSourceComma_hom_ext
    rw [fixedSourceCommaEquiv_precomp, fixedSourceCommaEquiv_lift]
    refine Prod.ext ?_ ?_
    · have := mono_targetInclusion g
      apply (cancel_mono (correspondence g).targetInclusion).1
      rw [Category.assoc, ht, ← hH₁, ← hE, SSet.ι₁_comp_assoc]
    · dsimp only
      rw [← Category.assoc, hE, hHs]

end

end HigherToposTheory
