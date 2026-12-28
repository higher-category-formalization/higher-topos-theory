module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscreteCocone
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.DescentToDiscreteObjects
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.HypercoverDisplayedColimit

/-! The colimit of the constant point diagram on the actual chart index,
compared to the discrete coproduct by its labeled inclusions. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.FilteredDiagonalBaseChange HigherToposTheory.HypercoverDisplayedColimit
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

private instance (I : Type u) : FunctorToTypes.Small.{u} (chartIndex I) :=
  fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))

/-- The actual colimit cone chosen by the colimit functor at the diagonal point. -/
def chartPointColimitCone (I : Type u) : simplicialRightCone (chartIndex I) ⟶ spaces.{u} :=
  spaceColimitCone (chartIndex I) ≫ evalAtVertex
    (coconeDiagramVertex (SSet.const (spaces.ofKan onePointSpace.{u}))) spaces.{u}

theorem chartPointColimitCone_base (I : Type u) :
    colimitConeDiagram (chartPointColimitCone I) = SSet.const (spaces.ofKan onePointSpace.{u}) :=
  (spaceColimitFunctor_vertex (I := chartIndex I) (SSet.const (spaces.ofKan onePointSpace.{u}))).1

theorem chartPointColimitCone_isColimit (I : Type u) :
    IsColimitDiagram (chartPointColimitCone I) :=
  (spaceColimitFunctor_vertex (I := chartIndex I) (SSet.const (spaces.ofKan onePointSpace.{u}))).2.1

/-- The apex of the actual chart-diagonal point cone. -/
abbrev chartPointColimit (I : Type u) := colimitConeApex (chartPointColimitCone I)

/-- The two actual chart colimit cones have the same base. -/
theorem chartPointColimit_base_eq (I : Type u) :
    colimitConeDiagram (chartPointColimitCone I) = colimitConeDiagram (chartDiscreteCoproduct I) :=
  (chartPointColimitCone_base I).trans (chartDiscreteCoproduct_diagram I).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem exists_chartCoproductIso (I : Type u) :
    ∃ f : HomotopyCategory.mk (chartPointColimit I) ≅
        HomotopyCategory.mk (colimitConeApex (chartDiscreteCoproduct I)),
      ∀ v : (chartIndex I) _⦋0⦌, homMk (colimitConeLeg (chartPointColimitCone I) v) ≫ f.hom =
        eqToHom (congrArg HomotopyCategory.mk
          (congrArg (fun F ↦ F.app (op ⦋0⦌) v) (chartPointColimit_base_eq I))) ≫
          homMk (colimitConeLeg (chartDiscreteCoproduct I) v) := by
  let q := chartPointColimitCone I
  let r := chartDiscreteCoproduct I
  have hb : colimitConeDiagram q = colimitConeDiagram r := chartPointColimit_base_eq I
  have hq := chartPointColimitCone_isColimit I
  have hr := chartDiscreteCoproduct_isColimit I
  have ht : IsTruncatedObject 0 (colimitConeApex r) := by
    rw [chartDiscreteCoproduct_apex]
    exact isTruncatedObject_ofKan_discreteKan I
  have hbase : AreHomotopic (colimitConeDiagram q) (colimitConeDiagram r) :=
    hb ▸ AreHomotopic.refl _
  obtain ⟨a⟩ := hq.nonempty_apex_iso hr hbase
  have hs := (isTruncatedObject_iff_of_iso a 0).2 ht
  have mate {q₁ q₂ : simplicialRightCone (chartIndex I) ⟶ spaces.{u}}
      (h₁ : IsColimitDiagram q₁) (h₂ : IsTruncatedObject 0 (colimitConeApex q₂))
      (h : colimitConeDiagram q₁ = colimitConeDiagram q₂) :
      ∃ m, ∀ v : (chartIndex I) _⦋0⦌, homMk (colimitConeLeg q₁ v) ≫ m =
        eqToHom (congrArg HomotopyCategory.mk (congrArg (fun F ↦ F.app (op ⦋0⦌) v) h)) ≫
          homMk (colimitConeLeg q₂ v) := by
    refine h₁.exists_homMk_colimitConeLeg_comp_eq h₂ _ ?_
    intro v w e
    generalize colimitConeDiagram q₁ = F at h ⊢
    subst F
    simpa only [eqToHom_refl, Category.id_comp] using homMk_map_comp_homMk_colimitConeLeg q₂ e
  have unique {Q : simplicialRightCone (chartIndex I) ⟶ spaces.{u}} (hQ : IsColimitDiagram Q)
      {T : spaces.{u} _⦋0⦌} (hT : IsTruncatedObject 0 T)
      {f g : HomotopyCategory.mk (colimitConeApex Q) ⟶ HomotopyCategory.mk T}
      (h : ∀ v, homMk (colimitConeLeg Q v) ≫ f = homMk (colimitConeLeg Q v) ≫ g) : f = g := by
    obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := exists_edge_of_homotopyCategory_hom g
    exact hQ.homMk_eq_of_isTruncatedObject hT h
  obtain ⟨f, hf⟩ := mate hq ht hb
  obtain ⟨g, hg⟩ := mate hr hs hb.symm
  refine ⟨⟨f, g, unique hq hs ?_, unique hr ht ?_⟩, hf⟩
  · intro v
    rw [← Category.assoc, hf, Category.assoc, hg, Category.comp_id, eqToHom_trans_assoc]
    simp
  · intro v
    rw [← Category.assoc, hg, Category.assoc, hf, Category.comp_id, eqToHom_trans_assoc]
    simp [r]

/-- The unique comparison of the two displayed chart colimits, chosen with
the leg equations as part of its specification. -/
def chartLabeledCoproductIso (I : Type u) :
    HomotopyCategory.mk (chartPointColimit I) ≅
      HomotopyCategory.mk (colimitConeApex (chartDiscreteCoproduct I)) :=
  (exists_chartCoproductIso I).choose

theorem chartLabeledCoproductIso_leg (I : Type u) (v : (chartIndex I) _⦋0⦌) :
    homMk (colimitConeLeg (chartPointColimitCone I) v) ≫ (chartLabeledCoproductIso I).hom =
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg (fun F ↦ F.app (op ⦋0⦌) v) (chartPointColimit_base_eq I))) ≫
        homMk (colimitConeLeg (chartDiscreteCoproduct I) v) :=
  (exists_chartCoproductIso I).choose_spec v

/-- The original point leg, with its source written as the one-point space. -/
def chartPointLeg {I : Type u} (i : I) :
    HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶ HomotopyCategory.mk (chartPointColimit I) :=
  let v := chartCoproductVertex i
  let e := (congrArg (fun F ↦ F.app (op ⦋0⦌) v) (chartPointColimitCone_base I)).trans
    (constMap_app_vertex (spaces.ofKan onePointSpace.{u}) v)
  eqToHom (congrArg HomotopyCategory.mk e.symm) ≫ homMk (colimitConeLeg (chartPointColimitCone I) v)

/-- The leg-compatible comparison with the discrete Kan space. -/
def chartLabeledDiscreteIso (I : Type u) :
    HomotopyCategory.mk (chartPointColimit I) ≅ HomotopyCategory.mk (spaces.ofKan (discreteKan I)) :=
  chartLabeledCoproductIso I ≪≫ eqToIso (congrArg HomotopyCategory.mk (chartDiscreteCoproduct_apex I))

set_option backward.isDefEq.respectTransparency false in
theorem chartPointLeg_labeledDiscreteIso {I : Type u} (i : I) :
    chartPointLeg i ≫ (chartLabeledDiscreteIso I).hom =
      homMk (spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint i) :
        onePointSpace.{u} ⟶ discreteKan I)) := by
  let v := chartCoproductVertex i
  dsimp only [chartPointLeg, chartLabeledDiscreteIso, Iso.trans_hom, eqToIso.hom]
  rw [Category.assoc, ← Category.assoc (homMk _), chartLabeledCoproductIso_leg]
  rw [homMk_transport _ _ (chartDiscreteCoproduct_leg i)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Any isomorphism with these displayed legs has the same comparison class. -/
theorem chartLabeledCoproductIso_unique (I : Type u)
    (f : HomotopyCategory.mk (chartPointColimit I) ≅
      HomotopyCategory.mk (colimitConeApex (chartDiscreteCoproduct I)))
    (hf : ∀ v : (chartIndex I) _⦋0⦌, homMk (colimitConeLeg (chartPointColimitCone I) v) ≫ f.hom =
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg (fun F ↦ F.app (op ⦋0⦌) v) (chartPointColimit_base_eq I))) ≫
        homMk (colimitConeLeg (chartDiscreteCoproduct I) v)) :
    f = chartLabeledCoproductIso I := by
  apply Iso.ext
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom f.hom
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom (chartLabeledCoproductIso I).hom
  rw [← ha, ← hb]
  refine (chartPointColimitCone_isColimit I).homMk_eq_of_isTruncatedObject ?_ ?_
  · rw [chartDiscreteCoproduct_apex]
    exact isTruncatedObject_ofKan_discreteKan I
  · intro v
    rw [ha, hb, hf, chartLabeledCoproductIso_leg]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
