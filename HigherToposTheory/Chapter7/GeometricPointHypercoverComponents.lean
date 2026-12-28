module

public import HigherToposTheory.Chapter7.GeometricPointEtaleCoproducts
public import HigherToposTheory.Chapter7.HypercoverComponentRealization

/-!
# Components of original strict hypercovers on the étale point basis

Every degree is presented by the actual coproduct of geometric points indexed
by its sections. The original operators and refinements give the scheme maps
between these coproducts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u

variable (K : Type u) [Field K] [IsSepClosed K]

abbrev PointHypercover := HypercoverIndex.Index (HypercoverIndex.ObjectClass.split (topology K) star)

/-- The actual simplicial étale schemes associated to the original literal hypercovers. -/
def schemeHypercoverDiagram : PointHypercover K ⥤
    (SimplexCategoryᵒᵖ ⥤ (base K).Etale) :=
  terminalComponentDiagram (op star) ⋙ (whiskeringRight _ _ _).obj (copiesFunctor K)

/-- Take geometric connected components of the original simplicial schemes. -/
def schemeComponentDiagram : PointHypercover K ⥤ SSet.{u} :=
  schemeHypercoverDiagram K ⋙ (whiskeringRight _ _ _).obj (schemeComponents K)

def stageIso (a : PointHypercover K) :
    a.obj.left.obj (op star) ≅ (schemeComponentDiagram K).obj a :=
  NatIso.ofComponents
    (fun n ↦ (copyLabel K ((a.obj.left.obj (op star)).obj n)).toIso)
    (fun g ↦ (copyLabelIso K).hom.naturality ((a.obj.left.obj (op star)).map g))

def diagramIso : terminalComponentDiagram (J := topology K) (X := star) (op star) ≅
    schemeComponentDiagram K :=
  NatIso.ofComponents (stageIso K) (fun r ↦ by
    ext n : 1
    exact (copyLabelIso K).hom.naturality ((r.hom.left.app (op star)).app n))

def terminalChart : IsTerminal (op (star : Chart.{u})) :=
  IsTerminal.ofUniqueHom (fun V ↦ (Discrete.eqToHom (Subsingleton.elim star.as V.unop.as)).op)
    (fun _ _ ↦ Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the canonical representing scheme on the point basis recovers the
original presheaf of sections without a chart decomposition hypothesis. -/
def schemePresheafIso (P : Chart.{u}ᵒᵖ ⥤ Type u) :
    P ≅ restrictedYoneda K (copiesOver K (P.obj (op star))) :=
  NatIso.ofComponents
    (fun V ↦
      P.mapIso (eqToIso (Subsingleton.elim V (op star))) ≪≫
        (copyLabel K (P.obj (op star))).toIso ≪≫
          (chartComponentEquiv K (copiesOver K (P.obj (op star)))).toIso.symm)
    (fun {V W} f ↦ by
      have hV : V = op star := Subsingleton.elim _ _
      have hW : W = op star := Subsingleton.elim _ _
      subst V W
      rw [show f = 𝟙 _ from Subsingleton.elim _ _, P.map_id,
        (restrictedYoneda K (copiesOver K (P.obj (op star)))).map_id,
        Category.id_comp, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
/-- The representing scheme transports each original morphism by reindexing its copies. -/
theorem schemePresheafIso_natural {P Q : Chart.{u}ᵒᵖ ⥤ Type u} (f : P ⟶ Q) :
    f ≫ (schemePresheafIso K Q).hom = (schemePresheafIso K P).hom ≫
      restrictedYonedaMap K (copiesMap K (f.app (op star))) := by
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  have hV : V = op star := Subsingleton.elim _ _
  subst V
  let A := P.obj (op star)
  let B := Q.obj (op star)
  let g := f.app (op star)
  let T := copiesOver K A
  let U := copiesOver K B
  let e₀ := chartComponentEquiv K T
  let e₁ := chartComponentEquiv K U
  change e₁.symm (copyLabel K B
      (Q.map (eqToHom (Subsingleton.elim _ _)) (g x))) =
    e₀.symm (copyLabel K A (P.map (eqToHom (Subsingleton.elim _ _)) x)) ≫ copiesMap K g
  have h : eqToHom (Subsingleton.elim (op (star : Chart.{u})) (op star)) =
      𝟙 (op (star : Chart.{u})) := Subsingleton.elim _ _
  rw [h, Q.map_id, P.map_id]
  apply e₁.injective
  change e₁ (e₁.symm (copyLabel K B (g x))) =
    e₁ (e₀.symm (copyLabel K A x) ≫ copiesMap K g)
  rw [Equiv.apply_symm_apply]
  exact (copyLabel_natural K g x).trans
    ((congrArg (copiesMap K g).left.continuous.connectedComponentsMap
      (e₀.apply_symm_apply (copyLabel K A x))).symm.trans
        (chartComponentEquiv_natural K (copiesMap K g) (e₀.symm (copyLabel K A x))).symm)

def originalLevelSchemeIso (a : PointHypercover K) (n : SimplexCategoryᵒᵖ) :
    a.obj.left ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n ≅
      restrictedYoneda K (((schemeHypercoverDiagram K).obj a).obj n) :=
  schemePresheafIso K _

set_option backward.isDefEq.respectTransparency false in
/-- The original étale component diagram with its degreewise universal cocones. -/
def schemeComponentRealization : ComponentRealization (schemeComponentDiagram K) where
  legs a := (coconeOfDiagramTerminal terminalChart a.obj.left).ι ≫
    (Functor.const _).map ((diagramIso K).hom.app a)
  naturality {a b} r := by
    apply NatTrans.ext
    funext V
    let t := terminalChart.from V
    change r.hom.left.app V ≫ (b.obj.left.map t ≫ (stageIso K b).hom) =
      (a.obj.left.map t ≫ (stageIso K a).hom) ≫ (schemeComponentDiagram K).map r
    rw [← Category.assoc, ← r.hom.left.naturality t]
    simp only [Category.assoc]
    exact congrArg (fun k ↦ a.obj.left.map t ≫ k) ((diagramIso K).hom.naturality r)
  isColimitDegree a n := by
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
    exact IsColimit.ofIsoColimit
      (isColimitOfPreserves ev (colimitOfDiagramTerminal terminalChart a.obj.left))
      (Cocone.ext ((stageIso K a).app n) (fun _ ↦ rfl))

set_option backward.isDefEq.respectTransparency false in
/-- The realization leg computes the actual chart-component cocone on the section
corresponding to the given original simplex. -/
theorem schemeComponentRealization_leg (a : PointHypercover K) (n : SimplexCategoryᵒᵖ)
    (V : Chart.{u}ᵒᵖ) (x : (a.obj.left.obj V).obj n) :
    (((schemeComponentRealization K).legs a).app V).app n x =
      (componentCocone K (((schemeHypercoverDiagram K).obj a).obj n)).ι.app V
        ((originalLevelSchemeIso K a n).hom.app V x) := by
  let A := (a.obj.left.obj (op star)).obj n
  let T := copiesOver K A
  have h : (eqToHom (Subsingleton.elim V (op star)) : V ⟶ op star) =
      terminalChart.from V := Subsingleton.elim _ _
  change copyLabel K A ((a.obj.left.map (terminalChart.from V)).app n x) =
    (componentCocone K T).ι.app V ((chartComponentEquiv K T).symm
      (copyLabel K A ((a.obj.left.map (eqToHom (Subsingleton.elim V (op star)))).app n x)))
  rw [h]
  exact ((componentCocone_apply K T V _).trans (Equiv.apply_symm_apply _ _)).symm

/-- The represented-presheaf presentation respects the original strict refinement. -/
theorem originalLevelSchemeIso_refinement {a b : PointHypercover K} (r : a ⟶ b)
    (n : SimplexCategoryᵒᵖ) :
    whiskerRight r.hom.left ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n) ≫
        (originalLevelSchemeIso K b n).hom =
      (originalLevelSchemeIso K a n).hom ≫
        restrictedYonedaMap K (((schemeHypercoverDiagram K).map r).app n) :=
  schemePresheafIso_natural K _

/-- Read the original strict component diagram as the geometric scheme diagram. -/
def originalSchemeComponentIso : strictComponentDiagram (topology K) star ≅
    schemeComponentDiagram K :=
  (schemeComponentRealization K).diagramIso

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
