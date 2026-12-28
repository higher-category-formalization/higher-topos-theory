module

public import HigherToposTheory.Chapter7.DisjointEtaleChartResolution
import all HigherToposTheory.Chapter7.DisjointEtaleChartResolution
public import HigherToposTheory.Chapter7.ChartComponentCocone

/-! A chart-generated level acquires no further identifications when its
geometric components are mapped to the full affine colimit. -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet
open HigherToposTheory.HypercoverFiniteRefinement
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

private def chartHomLabels {L : Type u} (q : L → I) :
    L ≃ Σ i, Σ l, smallAffineSummand K i ⟶ smallAffineSummand K (q l) where
  toFun l := ⟨q l, l, 𝟙 _⟩
  invFun z := z.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, l, f⟩
    obtain ⟨g, hg⟩ := (smallAffineBasis K).map_surjective
      (X := Discrete.mk i) (Y := Discrete.mk (q l)) f
    have hi : i = q l := Discrete.eq_of_hom g
    subst i
    have hg' : g = 𝟙 _ := Subsingleton.elim _ _
    have hf : f = 𝟙 _ := hg.symm.trans
      ((congrArg (smallAffineBasis K).map hg').trans ((smallAffineBasis K).map_id _))
    let label (h : smallAffineSummand K (q l) ⟶ smallAffineSummand K (q l)) :
        Σ i, Σ j, smallAffineSummand K i ⟶ smallAffineSummand K (q j) := ⟨q l, l, h⟩
    exact congrArg label hf.symm

omit [Finite I] [∀ i, IsSepClosed (K i)] in
private theorem chartEvaluation_bijective {L : Type u} (q : L → I)
    {A : (SmallAffineEtale K)ᵒᵖ ⥤ Type u}
    (e : A ≅ ∐ fun l ↦ yoneda.obj (smallAffineSummand K (q l))) (i : I) :
    Function.Bijective (fun z : Σ l, smallAffineSummand K i ⟶ smallAffineSummand K (q l) ↦
      ((Sigma.ι (fun l ↦ yoneda.obj (smallAffineSummand K (q l))) z.1 ≫ e.inv).app
        (op (smallAffineSummand K i))) z.2) := by
  let d := fun l ↦ yoneda.obj (smallAffineSummand K (q l))
  let V := op (smallAffineSummand K i)
  let F := (evaluation _ (Type u)).obj V
  let c : Cofan d := Cofan.mk A (fun l ↦ Sigma.ι d l ≫ e.inv)
  have hc : IsColimit c :=
    IsColimit.ofIsoColimit (colimit.isColimit (Discrete.functor d)) (Cocone.ext e.symm (by
      rintro ⟨l⟩
      rfl))
  let c' := Cofan.mk (F.obj A) (fun l ↦ F.map (c.inj l))
  have hc' : IsColimit c' := isColimitCofanMkObjOfIsColimit F d (fun l ↦ c.inj l) hc
  exact (Cofan.nonempty_isColimit_iff_bijective_fromSigma c').1 ⟨hc'⟩

private theorem typeEqToIso_apply {X Y : Type u} (e : X = Y) (x : X) :
    (eqToIso e).hom x = Equiv.cast e x := by
  cases e
  rfl

/-- At every chart-generated split stage the actual comparison
from scheme components to the affine colimit is a simplicial isomorphism. -/
theorem schemeToAffineColimit_isIso_of_chartGenerated (a : OriginalHypercover K)
    (ha : ChartGenerated K a) : IsIso (schemeToAffineColimit K a) := by
  unfold ChartGenerated at ha
  have h (n : SimplexCategoryᵒᵖ) : IsIso ((schemeToAffineColimit K a).app n) := by
    obtain ⟨⟨m⟩⟩ := n
    obtain ⟨L, q, ⟨e⟩⟩ := ha m
    let A := (levels a.obj.left).obj (op ⦋m⦌)
    let d := fun l : L ↦ yoneda.obj (smallAffineSummand K (q l))
    let f := fun (i : I) ↦ Equiv.ofBijective _ (chartEvaluation_bijective K q e i)
    let g : L ≃ ((originalSchemeComponents K).obj a).obj (op ⦋m⦌) :=
      (chartHomLabels K q).trans ((Equiv.sigmaCongrRight f).trans (originalSchemeLabel K a (op ⦋m⦌)))
    let S := ((originalSchemeStage K a).obj (op ⦋m⦌)).left
    let castIso := originalSchemeComponents_obj K a (op ⦋m⦌)
    let lab : ConnectedComponents S ≃ L := (g.trans (Equiv.cast castIso)).symm
    let c := ChartComponentCocone.cocone e lab
    let hc := ChartComponentCocone.isColimit e lab
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌)
    let z := ev.mapCocone (colimit.cocone a.obj.left)
    let hz := isColimitOfPreserves ev (colimit.isColimit a.obj.left)
    let cmp := hc.coconePointUniqueUpToIso hz
    have readback (l : L) :
        c.ι.app (op (smallAffineSummand K (q l))) (((Sigma.ι d l ≫ e.inv).app
          (op (smallAffineSummand K (q l)))) (𝟙 _)) = lab.symm l := by
      have h := ChartComponentCocone.onChart e lab l
      have hh := congrArg (yonedaEquiv
        (X := smallAffineSummand K (q l))
        (F := (Functor.const (SmallAffineEtale K)ᵒᵖ).obj (ConnectedComponents S))) h
      rwa [Equiv.apply_symm_apply] at hh
    have hcomp : (schemeToAffineColimit K a).app (op ⦋m⦌) = (eqToIso castIso).hom ≫ cmp.hom := by
      apply ConcreteCategory.hom_ext
      intro z
      obtain ⟨l, rfl⟩ := g.surjective z
      have h := hc.comp_coconePointUniqueUpToIso_hom hz (op (smallAffineSummand K (q l)))
      have hh := ConcreteCategory.congr_hom h (((Sigma.ι d l ≫ e.inv).app
        (op (smallAffineSummand K (q l)))) (𝟙 _))
      change cmp.hom (c.ι.app _ _) = _ at hh
      rw [readback] at hh
      change _ = cmp.hom ((eqToIso castIso).hom (g l))
      rw [typeEqToIso_apply]
      change _ = cmp.hom (lab.symm l)
      rw [hh]
      exact schemeToAffineColimit_label K a _ (q l) _
    rw [hcomp]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
