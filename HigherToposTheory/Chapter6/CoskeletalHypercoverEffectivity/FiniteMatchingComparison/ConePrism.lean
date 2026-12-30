module

public import HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter4.FatJoinProduct
public import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Comparisons of cones with a fixed base

A cylinder of ordinary cones fixed on their base determines an edge in the fat
overcategory. The comparison with the ordinary overcategory carries this edge's
homotopy class back while retaining its original apex edge class.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

noncomputable section

local notation "I" => (Δ[1] : SSet)
local notation "pt" => (Δ[0] : SSet)
local notation "toPt" => SSet.stdSimplex.isTerminalObj₀.from

abbrev coneEndpoint (i : Fin 2) : pt ⟶ I :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

abbrev coneEndMap (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ I :=
  lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))

private def prismParameter (K : SSet.{u}) :
    ((I ⊗ K) ⊗ I) ⟶ I := fst _ _ ≫ fst _ _

private def prismBase (K : SSet.{u}) :
    ((I ⊗ K) ⊗ I) ⟶ (pt ⊗ K) ⊗ I :=
  (toPt I ⊗ₘ 𝟙 K) ▷ I

private def prismCylinder (K : SSet.{u}) :
    ((I ⊗ K) ⊗ I) ⟶ (fatJoin pt K) ⊗ I :=
  lift (prismBase K ≫ fatJoinCylinder pt K) (prismParameter K)

private theorem prismCylinder_initial (K : SSet.{u}) :
    SSet.ι₀ ≫ prismCylinder K =
      fst I K ≫ lift (toPt I ≫ fatJoinInl pt K) (𝟙 I) := by
  rw [prismCylinder, comp_lift, comp_lift]
  congr 1
  · rw [prismBase, ← Category.assoc, SSet.ι₀_comp, Category.assoc, ι₀_fatJoinCylinder,
      tensorHom_fst_assoc]

private theorem prismCylinder_final (K : SSet.{u}) :
    SSet.ι₁ ≫ prismCylinder K =
      lift (snd I K) (fst I K) ≫ (fatJoinInr pt K ▷ I) := by
  rw [prismCylinder, comp_lift]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, whiskerRight_fst, lift_fst]
    rw [prismBase, ← Category.assoc, SSet.ι₁_comp, Category.assoc, ι₁_fatJoinCylinder,
      tensorHom_snd_assoc, Category.id_comp, lift_fst_assoc]
  · simp [prismParameter, SSet.ι₁]

/-- A cylinder of specified cones, constant on their entire base, gives a morphism of
those cones in the fat overcategory with the original apex edge. -/
theorem exists_fatJoinComparison_of_fixedBaseCylinder
    {K X : SSet.{u}} (p : K ⟶ X)
    (H : (simplicialJoin pt K) ⊗ I ⟶ X)
    (hBase : (simplicialJoinInr pt K ▷ I) ≫ H = fst K I ≫ p) :
    ∃ h : fatJoin I K ⟶ X,
      fatJoinInr I K ≫ h = p ∧
      fatJoinInl I K ≫ h =
        lift (toPt I ≫ simplicialJoinInl pt K) (𝟙 I) ≫ H ∧
      ∀ i : Fin 2, fatJoin.map (coneEndpoint i) (𝟙 K) ≫ h =
        fatJoinComparison pt K ≫ coneEndMap (simplicialJoin pt K) i ≫ H := by
  let c := (fatJoinComparison pt K ▷ I) ≫ H
  have hc : (fatJoinInr pt K ▷ I) ≫ c = fst K I ≫ p := by
    dsimp only [c]
    rw [← comp_whiskerRight_assoc, fatJoinInr_comparison]
    exact hBase
  let a := lift (toPt I ≫ fatJoinInl pt K) (𝟙 I) ≫ c
  let d := prismCylinder K ≫ c
  have h₀ : SSet.ι₀ ≫ d = fst I K ≫ a := by
    dsimp [d, a]
    rw [← Category.assoc, prismCylinder_initial]
    simp only [Category.assoc]
  have h₁ : SSet.ι₁ ≫ d = snd I K ≫ p := by
    dsimp only [d]
    rw [← Category.assoc, prismCylinder_final, Category.assoc, hc, lift_fst_assoc]
  let h := fatJoin.desc a d p h₀ h₁
  refine ⟨h, fatJoin.inr_desc .., ?_, ?_⟩
  · rw [fatJoin.inl_desc]
    dsimp only [a, c]
    rw [← Category.assoc, lift_whiskerRight, Category.assoc, fatJoinInl_comparison]
  · intro i
    have hEnd :
        fatJoin.map (coneEndpoint i) (𝟙 K) ≫ h = coneEndMap (fatJoin pt K) i ≫ c := by
      apply fatJoin.hom_ext
      · simp only [fatJoin.inl_map_assoc, h, fatJoin.inl_desc, a, comp_lift_assoc,
          Category.comp_id]
        congr 2
        rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.comp_from,
          SSet.stdSimplex.isTerminalObj₀.from_self, Category.id_comp]
      · simp only [fatJoin.cylinder_map_assoc, h, fatJoin.cylinder_desc, d, prismCylinder,
          comp_lift_assoc, prismParameter, prismBase, whiskerRight_fst_assoc, Category.comp_id]
        congr 2
        · rw [← comp_whiskerRight_assoc, tensorHom_comp_tensorHom,
            SSet.stdSimplex.isTerminalObj₀.comp_from, SSet.stdSimplex.isTerminalObj₀.from_self,
            Category.comp_id, id_tensorHom_id, id_whiskerRight, Category.id_comp]
      · simp only [fatJoin.inr_map_assoc, Category.id_comp, h, fatJoin.inr_desc]
        rw [← Category.assoc, show fatJoinInr pt K ≫ coneEndMap (fatJoin pt K) i =
              coneEndMap K i ≫ (fatJoinInr pt K ▷ I) from rfl, Category.assoc, hc, lift_fst_assoc,
          Category.id_comp]
    rw [hEnd]
    dsimp only [c]
    rw [← Category.assoc, show coneEndMap (fatJoin pt K) i ≫ (fatJoinComparison pt K ▷ I) =
        fatJoinComparison pt K ≫ coneEndMap (simplicialJoin pt K) i from rfl, Category.assoc]

/-- The actual vertex representing the supplied cone with fixed base. -/
def fixedConeVertex {K X : SSet.{u}} (p : K ⟶ X)
    (q : simplicialJoin pt K ⟶ X) (hq : simplicialJoinInr pt K ≫ q = p) :
    (simplicialOvercategory p) _⦋0⦌ :=
  SSet.yonedaEquiv ((simplicialOvercategoryHomEquiv p pt).symm ⟨q, hq⟩)

theorem cylinderEndpoint_base {K X : SSet.{u}} {p : K ⟶ X}
    (H : simplicialJoin pt K ⊗ I ⟶ X)
    (hBase : (simplicialJoinInr pt K ▷ I) ≫ H = fst K I ≫ p)
    (i : Fin 2) :
    simplicialJoinInr pt K ≫ (coneEndMap (simplicialJoin pt K) i ≫ H) = p := by
  rw [← Category.assoc, show simplicialJoinInr pt K ≫ coneEndMap (simplicialJoin pt K) i =
      coneEndMap K i ≫ (simplicialJoinInr pt K ▷ I) from rfl, Category.assoc, hBase,
    lift_fst_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A cylinder fixed on the original base gives a map of the two original thin cones
whose homotopy class projects to the cylinder's actual apex edge. -/
theorem exists_projectedConeEdge_of_fixedBaseCylinder
    {K X : SSet.{u}} [X.Quasicategory] (p : K ⟶ X)
    (H : (simplicialJoin pt K) ⊗ I ⟶ X)
    (hBase : (simplicialJoinInr pt K ▷ I) ≫ H = fst K I ≫ p) :
    let q (i : Fin 2) := fixedConeVertex p (coneEndMap (simplicialJoin pt K) i ≫ H)
      (cylinderEndpoint_base H hBase i)
    let over := simplicialOvercategoryProjection p
    ∃ e : SSet.Edge (q 0) (q 1),
      ∃ apex : SSet.Edge (over.app (op ⦋0⦌) (q 0)) (over.app (op ⦋0⦌) (q 1)),
        apex.edge = SSet.yonedaEquiv (lift (toPt I ≫ simplicialJoinInl pt K) (𝟙 I) ≫ H) ∧
        SSet.HomotopyCategory.homMk (e.map over) = SSet.HomotopyCategory.homMk apex := by
  intro q over
  obtain ⟨h, hBase', hApex, hEnd⟩ := exists_fatJoinComparison_of_fixedBaseCylinder p H hBase
  let t := (fatOvercategoryHomEquiv p I).symm ⟨h, hBase'⟩
  let thinToFat := fatOvercategoryComparison p
  have ht (i : Fin 2) : SSet.yonedaEquiv (coneEndpoint i ≫ t) =
      thinToFat.app (op ⦋0⦌) (q i) := by
    change SSet.yonedaEquiv (coneEndpoint i ≫ t) =
      thinToFat.app (op ⦋0⦌) (SSet.yonedaEquiv
        ((simplicialOvercategoryHomEquiv p pt).symm ⟨_, _⟩))
    rw [← SSet.yonedaEquiv_comp]
    congr 1
    apply (fatOvercategoryHomEquiv p pt).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_naturality, fatOvercategoryHomEquiv_comparison]
    dsimp only [t]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hEnd i
  let f : SSet.Edge (thinToFat.app (op ⦋0⦌) (q 0)) (thinToFat.app (op ⦋0⦌) (q 1)) :=
    SSet.Edge.mk (SSet.yonedaEquiv t)
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          SSet.stdSimplex.δ_one_eq_const]
        exact (Equiv.eq_symm_apply _).2 (ht 0))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          SSet.stdSimplex.δ_zero_eq_const]
        exact (Equiv.eq_symm_apply _).2 (ht 1))
  let P := SSet.mapHomotopyCategory thinToFat
  let : P.IsEquivalence := (isCategoricalEquivalence_fatOvercategoryComparison p).isEquivalence_mapHomotopyCategory
  let d : SSet.HomotopyCategory.mk (q 0) ⟶ SSet.HomotopyCategory.mk (q 1) :=
    P.preimage (SSet.HomotopyCategory.homMk f)
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom d
  let fatProj := fatOvercategoryProjection p
  have hProj := fatOvercategoryComparison_projection p
  have hsrc : fatProj.app (op ⦋0⦌) (thinToFat.app (op ⦋0⦌) (q 0)) =
      over.app (op ⦋0⦌) (q 0) := ConcreteCategory.congr_hom (congr_app hProj _) _
  have htgt : fatProj.app (op ⦋0⦌) (thinToFat.app (op ⦋0⦌) (q 1)) =
      over.app (op ⦋0⦌) (q 1) := ConcreteCategory.congr_hom (congr_app hProj _) _
  let apex := SSet.Edge.mk (f.map fatProj).edge
    ((f.map fatProj).src_eq.trans hsrc) ((f.map fatProj).tgt_eq.trans htgt)
  refine ⟨e, apex, ?_, ?_⟩
  · have hp := fatOvercategoryProjection_homEquiv p t
    dsimp only [t] at hp
    rw [Equiv.apply_symm_apply, hApex] at hp
    change fatProj.app (op ⦋1⦌) (SSet.yonedaEquiv t) = _
    rw [← SSet.yonedaEquiv_comp, hp]
  · have hProof (g : fatOvercategory p ⟶ X) :
        ∀ (w : simplicialOvercategory p ⟶ X) (hw : thinToFat ≫ g = w),
        let f' := f.map g
        let apex' := SSet.Edge.mk f'.edge
          (f'.src_eq.trans (ConcreteCategory.congr_hom (congr_app hw _) _))
          (f'.tgt_eq.trans (ConcreteCategory.congr_hom (congr_app hw _) _))
        SSet.HomotopyCategory.homMk (e.map w) = SSet.HomotopyCategory.homMk apex' := by
      intro w hw
      subst w
      change SSet.HomotopyCategory.homMk ((e.map thinToFat).map g) =
        SSet.HomotopyCategory.homMk (f.map g)
      change (SSet.mapHomotopyCategory g).map (P.map (SSet.HomotopyCategory.homMk e)) = _
      rw [he, P.map_preimage]
      rfl
    exact hProof fatProj over hProj

/-- An actual edge which is the identity on the entire restricted diagram
has a cylinder which is constant on that restriction. -/
theorem uncurry_of_edge_fixed_on_restriction {A B X : SSet.{u}}
    (i : A ⟶ B) (U : B ⟶ X) {V : ((ihom B).obj X) _⦋0⦌}
    (e : ((ihom B).obj X).Edge (functionSpaceVertexEquiv B X U) V)
    (h : (e.map ((pre i).app X)).edge =
      (SSet.Edge.id (((pre i).app X).app (op ⦋0⦌) (functionSpaceVertexEquiv B X U))).edge) :
    (i ▷ Δ[1]) ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = fst A Δ[1] ≫ i ≫ U := by
  rw [← uncurry_pre_app, SSet.yonedaEquiv_symm_comp]
  change uncurry (SSet.yonedaEquiv.symm (e.map ((pre i).app X)).edge) = _
  rw [h, functionSpaceVertexEquiv_pre]
  change uncurry (SSet.yonedaEquiv.symm (((ihom A).obj X).σ 0 (functionSpaceVertexEquiv A X (i ≫ U)))) = _
  rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm]
  rw [show SSet.stdSimplex.σ (0 : Fin 1) =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) from
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact uncurry_functionSpaceDiagramPoint (i ≫ U) _

end
end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
