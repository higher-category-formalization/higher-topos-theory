module

public import HigherToposTheory.Chapter7.GeometricPointEtaleSite
public import HigherToposTheory.Chapter7.ChartComponentCocone
public import HigherToposTheory.Chapter7.SplitHypercoverResolution

/-!
# The geometric component cocone on the étale point basis
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u
variable (K : Type u) [Field K] [IsSepClosed K]

/-- Restrict the actual represented presheaf of an étale scheme to the point basis. -/
abbrev restrictedYoneda (T : (base K).Etale) : Chart.{u}ᵒᵖ ⥤ Type u :=
  (inclusion K).op ⋙ yoneda.obj T

def restrictedYonedaMap {T U : (base K).Etale} (f : T ⟶ U) :
    restrictedYoneda K T ⟶ restrictedYoneda K U :=
  whiskerLeft (inclusion K).op (yoneda.map f)

def chartCofan (T : (base K).Etale) :
    Cofan (fun _ : point K ⟶ T ↦ yoneda.obj (star : Chart.{u})) :=
  Cofan.mk (restrictedYoneda K T) (fun f ↦ yonedaEquiv.symm f)

omit [IsSepClosed K] in
theorem chartCofan_apply (T : (base K).Etale) (f : point K ⟶ T)
    (V : Chart.{u}ᵒᵖ) (g : V.unop ⟶ star) :
    ((chartCofan K T).inj f).app V g = f := by
  change (𝟙 (point K)) ≫ f = f
  exact Category.id_comp _

/-- The coproduct presentation exists for each actual étale scheme over the point. -/
def chartCofan_isColimit (T : (base K).Etale) : IsColimit (chartCofan K T) :=
  SplitHypercoverResolution.isColimitOfBijective _ (fun V ↦ by
    constructor
    · rintro ⟨f, g⟩ ⟨f', g'⟩ h
      have hf : f = f' := (chartCofan_apply K T f V g).symm.trans
        (h.trans (chartCofan_apply K T f' V g'))
      subst f'
      exact congrArg (Sigma.mk f) (Subsingleton.elim (α := V.unop ⟶ star) g g')
    · intro f
      let g : V.unop ⟶ star := Discrete.eqToHom (Subsingleton.elim _ _)
      exact ⟨⟨f, g⟩, chartCofan_apply K T f V g⟩)

def chartPresentation (T : (base K).Etale) :
    restrictedYoneda K T ≅ ∐ fun _ : point K ⟶ T ↦ yoneda.obj (star : Chart.{u}) :=
  (chartCofan_isColimit K T).coconePointUniqueUpToIso (colimit.isColimit _)

def componentCocone (T : (base K).Etale) : Cocone (restrictedYoneda K T) :=
  ChartComponentCocone.cocone (chartPresentation K T) (chartComponentEquiv K T).symm

/-- The components of the scheme are the colimit of its represented presheaf on the basis. -/
def componentCocone_isColimit (T : (base K).Etale) : IsColimit (componentCocone K T) :=
  ChartComponentCocone.isColimit (chartPresentation K T) (chartComponentEquiv K T).symm

set_option backward.isDefEq.respectTransparency false in
theorem componentCocone_apply (T : (base K).Etale) (V : Chart.{u}ᵒᵖ) (f : point K ⟶ T) :
    (componentCocone K T).ι.app V f = chartComponentEquiv K T f := by
  have inj : Sigma.ι (fun _ : point K ⟶ T ↦ yoneda.obj (star : Chart.{u})) f ≫
      (chartPresentation K T).inv = (chartCofan K T).inj f :=
    (chartCofan_isColimit K T).comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) ⟨f⟩
  have h := ChartComponentCocone.onChart (chartPresentation K T) (chartComponentEquiv K T).symm f
  rw [inj] at h
  let g : V.unop ⟶ star := Discrete.eqToHom (Subsingleton.elim _ _)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h V) g
  change (componentCocone K T).ι.app V (((chartCofan K T).inj f).app V g) =
    (yonedaEquiv.symm (chartComponentEquiv K T f) :
      yoneda.obj star ⟶ (Functor.const _).obj (ConnectedComponents T.left)).app V g at e
  rw [chartCofan_apply K T f V g] at e
  exact e

/-- The component cocones intertwine the original scheme morphism and its component function. -/
theorem componentCocone_natural {T U : (base K).Etale} (g : T ⟶ U) :
    restrictedYonedaMap K g ≫ (componentCocone K U).ι =
      (componentCocone K T).ι ≫ (Functor.const _).map
        (TypeCat.ofHom g.left.continuous.connectedComponentsMap) := by
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro f
  change (componentCocone K U).ι.app V (f ≫ g) =
    g.left.continuous.connectedComponentsMap ((componentCocone K T).ι.app V f)
  exact (componentCocone_apply K U V (f ≫ g)).trans
    ((chartComponentEquiv_natural K g f).trans
      (congrArg g.left.continuous.connectedComponentsMap (componentCocone_apply K T V f).symm))

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
