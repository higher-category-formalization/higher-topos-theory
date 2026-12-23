module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseRelative
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafBarDegreewiseRelative
import all HigherToposTheory.Chapter2.OrdinalStraightening

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
  (x : D) {d e p : SimplexCategoryᵒᵖ}

namespace MarkedBarRelativeFactorization

variable {v : (F.diagram.presheaf.value x).obj d}

/-- Restrict the original connector and coefficient along a vertical
simplex operator, while retaining the original smaller label. -/
def restrictDegree (k : d ⟶ e) :
    MarkedBarRelativeFactorization i F x d v ⥤
      MarkedBarRelativeFactorization i F x e ((F.diagram.presheaf.value x).map k v) where
  obj a :=
    ⟨a.label, (x ⟶[SSet.{u}] i.obj a.label).map k a.connector,
      (F.diagram.presheaf.value (i.obj a.label)).map k a.coefficient,
      (MarkedBarEvaluationFiber.barValueAct_map F x k a.connector a.coefficient).symm.trans
        (congrArg ((F.diagram.presheaf.value x).map k) a.augmentation)⟩
  map {a b} f := by
    change MarkedBarRelativeFactorization.Hom a b at f
    let z := (a.label ⟶[SSet.{u}] b.label).map k f.val
    let g := (i.map a.label b.label).app d f.val
    have h := (i.map a.label b.label).naturality_apply k f.val
    refine ⟨z, ?_⟩
    change barLabelComp ((x ⟶[SSet.{u}] i.obj a.label).map k a.connector)
      ((i.map a.label b.label).app e z) = (x ⟶[SSet.{u}] i.obj b.label).map k b.connector ∧
      barValueAct F ((i.map a.label b.label).app e z)
        ((F.diagram.presheaf.value _).map k b.coefficient) =
        (F.diagram.presheaf.value _).map k a.coefficient
    rw [h]
    exact ⟨(SimplicialPresheafDiagram.comp_map k a.connector g).symm.trans
      (congrArg ((x ⟶[SSet.{u}] i.obj b.label).map k) f.property.1),
      (MarkedBarEvaluationFiber.barValueAct_map F (i.obj a.label) k g b.coefficient).symm.trans
        (congrArg ((F.diagram.presheaf.value (i.obj a.label)).map k) f.property.2)⟩
  map_id a := Subtype.ext ((eId SSet.{u} a.label).naturality_apply k PUnit.unit).symm
  map_comp {a b c} f g := Subtype.ext (SimplicialPresheafDiagram.comp_map k f.val g.val)

end MarkedBarRelativeFactorization

/-- The original vertical map on the total relative nerve index updates
the evaluated value, all original label arrows, and the exact decoration. -/
def markedBarRelativeDegreeMap (k : d ⟶ e) :
    MarkedBarRelativeCategory i F x d ⥤ MarkedBarRelativeCategory i F x e :=
  Sigma.desc fun v ↦ MarkedBarRelativeFactorization.restrictDegree i F x k ⋙
      Sigma.incl ((F.diagram.presheaf.value x).map k v)

private theorem markedBarRelativeDegreeMap_labels (k : d ⟶ e) :
    markedBarRelativeDegreeMap i F x k ⋙ markedBarRelativeLabels i F x e =
      markedBarRelativeLabels i F x d ⋙ degreeRestriction B k := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at f
  cases f
  rfl

private theorem relativeDegreeMap_ext {C : Type u} [SmallCategory C]
    {T U : C ⥤ MarkedBarRelativeCategory i F x e}
    (h : ∀ a, T.obj a = U.obj a)
    (hLabel : T ⋙ markedBarRelativeLabels i F x e = U ⋙ markedBarRelativeLabels i F x e) :
    T = U := by
  refine CategoryTheory.Functor.ext h (fun a b f ↦ ?_)
  let P := markedBarRelativeLabels i F x e
  apply P.map_injective
  simp only [P.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom hLabel f

/-- The original total relative vertical operator respects identities. -/
theorem markedBarRelativeDegreeMap_id :
    markedBarRelativeDegreeMap i F x (𝟙 d) = 𝟭 (MarkedBarRelativeCategory i F x d) := by
  apply relativeDegreeMap_ext
  · rintro ⟨v, a⟩
    let h₀ := (F.diagram.presheaf.value x).map_id_apply d v
    refine Sigma.ext h₀ (relativeFactorization_heq h₀ rfl ?_ ?_)
    · let H := x ⟶[SSet.{u}] i.obj a.label
      change (H.map (𝟙 d) a.connector) ≍ a.connector
      exact heq_of_eq (H.map_id_apply d a.connector)
    · let H := F.diagram.presheaf.value (i.obj a.label)
      change (H.map (𝟙 d) a.coefficient) ≍ a.coefficient
      exact heq_of_eq (H.map_id_apply d a.coefficient)
  · rw [markedBarRelativeDegreeMap_labels, Functor.id_comp]
    have h : degreeRestriction B (𝟙 d) = 𝟭 _ := by
      exact congrArg Cat.Hom.toFunctor ((degreewiseCategory B).map_id d)
    rw [h, Functor.comp_id]

/-- The original total relative vertical operators compose strictly. -/
theorem markedBarRelativeDegreeMap_comp (k : d ⟶ e) (l : e ⟶ p) :
    markedBarRelativeDegreeMap i F x (k ≫ l) =
      markedBarRelativeDegreeMap i F x k ⋙ markedBarRelativeDegreeMap i F x l := by
  apply relativeDegreeMap_ext
  · rintro ⟨v, a⟩
    let h₀ := (F.diagram.presheaf.value x).map_comp_apply k l v
    refine Sigma.ext h₀ (relativeFactorization_heq h₀ rfl ?_ ?_)
    · let H := x ⟶[SSet.{u}] i.obj a.label
      change (H.map (k ≫ l) a.connector) ≍ H.map l (H.map k a.connector)
      exact heq_of_eq (H.map_comp_apply k l a.connector)
    · let H := F.diagram.presheaf.value (i.obj a.label)
      change (H.map (k ≫ l) a.coefficient) ≍ H.map l (H.map k a.coefficient)
      exact heq_of_eq (H.map_comp_apply k l a.coefficient)
  · have w : degreeRestriction B (k ≫ l) = degreeRestriction B k ⋙ degreeRestriction B l :=
      congrArg Cat.Hom.toFunctor ((degreewiseCategory B).map_comp k l)
    rw [markedBarRelativeDegreeMap_labels, w, Functor.assoc, markedBarRelativeDegreeMap_labels,
      ← Functor.assoc, ← markedBarRelativeDegreeMap_labels i F x k, Functor.assoc]

/-- Relabel the original intermediate factorization at a fixed degree
while retaining the original evaluated value and all decoration data. -/
def markedBarRelativeRelabel {A : SmallSimplicialCategory.{u}} (j : A ⟶ B) (d : SimplexCategoryᵒᵖ) :
    MarkedBarRelativeCategory (j ≫ i) F x d ⥤ MarkedBarRelativeCategory i F x d :=
  Sigma.desc fun v ↦ MarkedBarFamily.precomposeRelative i j ⋙ Sigma.incl v

private theorem markedBarRelativeRelabel_labels {A : SmallSimplicialCategory.{u}} (j : A ⟶ B)
    (d : SimplexCategoryᵒᵖ) :
    markedBarRelativeRelabel i F x j d ⋙ markedBarRelativeLabels i F x d =
      markedBarRelativeLabels (j ≫ i) F x d ⋙ degreeFunctor j d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at f
  cases f
  rfl

/-- Relabeling commutes exactly with each vertical simplex operator, in
particular on the unrestricted connector and the final coefficient. -/
theorem markedBarRelativeRelabel_vertical {A : SmallSimplicialCategory.{u}} (j : A ⟶ B) (k : d ⟶ e) :
    markedBarRelativeRelabel i F x j d ⋙ markedBarRelativeDegreeMap i F x k =
      markedBarRelativeDegreeMap (j ≫ i) F x k ⋙ markedBarRelativeRelabel i F x j e := by
  apply relativeDegreeMap_ext
  · rintro ⟨v, a⟩
    rfl
  · have h : degreeFunctor j d ⋙ degreeRestriction B k =
        degreeRestriction A k ⋙ degreeFunctor j e := by
      exact congrArg Cat.Hom.toFunctor ((degreewiseCategories.map j).naturality k).symm
    calc
      _ = (markedBarRelativeRelabel i F x j d ⋙ markedBarRelativeLabels i F x d) ⋙
            degreeRestriction B k := by
        rw [Functor.assoc, markedBarRelativeDegreeMap_labels, Functor.assoc]
      _ = markedBarRelativeLabels (j ≫ i) F x d ⋙ (degreeFunctor j d ⋙ degreeRestriction B k) := by
        rw [markedBarRelativeRelabel_labels, Functor.assoc]
      _ = markedBarRelativeLabels (j ≫ i) F x d ⋙ (degreeRestriction A k ⋙ degreeFunctor j e) := by rw [h]
      _ = _ := by
        rw [Functor.assoc, markedBarRelativeRelabel_labels, ← Functor.assoc, ← Functor.assoc,
          markedBarRelativeDegreeMap_labels, Functor.assoc]

/-- The ordinary relative factorization nerves form the original
vertically simplicial diagram of horizontal nerves. -/
def markedBarRelativeBisimplicial : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  { obj := fun d ↦ Cat.of (MarkedBarRelativeCategory i F x d)
    map := fun k ↦ (markedBarRelativeDegreeMap i F x k).toCatHom
    map_id := fun d ↦ Cat.ext (markedBarRelativeDegreeMap_id i F x (d := d))
    map_comp := fun k l ↦ Cat.ext (markedBarRelativeDegreeMap_comp i F x k l) } ⋙ nerveFunctor.{u, u}

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
