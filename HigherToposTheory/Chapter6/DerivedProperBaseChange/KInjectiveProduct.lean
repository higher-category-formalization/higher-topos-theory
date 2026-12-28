module

import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomologicalComplexLimits

open CategoryTheory CategoryTheory.Limits HomologicalComplex CategoryTheory.Category
open CategoryTheory.Preadditive

namespace HigherToposTheory.DerivedProperBaseChange

variable {C : Type*} [Category C] [Abelian C]
variable {ι : Type*} (J : ι → CochainComplex C ℤ) [HasLimitsOfShape (Discrete ι) C]

noncomputable section

def degreeLimit (d : ℤ) :
    IsLimit (Fan.mk ((∏ᶜ J).X d) (fun a => (Pi.π J a).f d)) :=
  (Fan.isLimitMapConeEquiv (eval C (.up ℤ) d) J (limit.cone _))
    (isLimitOfPreserves _ (limit.isLimit _))

def productHomotopyComponent {K : CochainComplex C ℤ} {f g : K ⟶ ∏ᶜ J}
    (h : ∀ a, Homotopy (f ≫ Pi.π J a) (g ≫ Pi.π J a)) (d e : ℤ) :
    K.X d ⟶ (∏ᶜ J).X e :=
  (degreeLimit J e).lift (Fan.mk (K.X d) (fun a => (h a).hom d e))

@[reassoc, simp]
lemma productHomotopyComponent_proj {K : CochainComplex C ℤ} {f g : K ⟶ ∏ᶜ J}
    (h : ∀ a, Homotopy (f ≫ Pi.π J a) (g ≫ Pi.π J a)) (d e : ℤ) (a : ι) :
    productHomotopyComponent J h d e ≫ (Pi.π J a).f e = (h a).hom d e :=
  (degreeLimit J e).fac _ (Discrete.mk a)

def homotopyIntoProduct {K : CochainComplex C ℤ} {f g : K ⟶ ∏ᶜ J}
    (h : ∀ a, Homotopy (f ≫ Pi.π J a) (g ≫ Pi.π J a)) : Homotopy f g where
  hom := productHomotopyComponent J h
  zero d e hde := by
    apply (degreeLimit J e).hom_ext
    intro a
    change _ ≫ (Pi.π J a.as).f e = _
    simpa only [productHomotopyComponent_proj, zero_comp] using (h a.as).zero d e hde
  comm d := by
    apply (degreeLimit J d).hom_ext
    intro a
    change f.f d ≫ (Pi.π J a.as).f d = (_ + _ + _) ≫ (Pi.π J a.as).f d
    simp only [add_comp, ← dNext_comp_right, ← prevD_comp_right, productHomotopyComponent_proj]
    exact (h a.as).comm d

theorem isKInjective_product [∀ a, (J a).IsKInjective] : (∏ᶜ J).IsKInjective where
  nonempty_homotopy_zero f hK := by
    refine ⟨homotopyIntoProduct J (g := 0) (fun a => ?_)⟩
    simpa only [zero_comp] using
      (CochainComplex.IsKInjective.nonempty_homotopy_zero (f ≫ Pi.π J a) hK).some

abbrev hquot := HomotopyCategory.quotient C (.up ℤ)

lemma homotopyProductBijective (T : HomotopyCategory C (.up ℤ)) :
    Function.Bijective (fun f : T ⟶ hquot.obj (∏ᶜ J) =>
      fun a => f ≫ hquot.map (Pi.π J a)) := by
  classical
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective T
  constructor
  · intro f g hfg
    obtain ⟨f, rfl⟩ := hquot.map_surjective f
    obtain ⟨g, rfl⟩ := hquot.map_surjective g
    refine HomotopyCategory.eq_of_homotopy _ _ (homotopyIntoProduct J fun a => ?_)
    apply HomotopyCategory.homotopyOfEq
    simpa only [Functor.map_comp] using congrFun hfg a
  · intro f
    choose lifts hlifts using fun a => hquot.map_surjective (f a)
    refine ⟨hquot.map (Pi.lift lifts), funext fun a => ?_⟩
    change hquot.map (Pi.lift lifts) ≫ hquot.map (Pi.π J a) = f a
    rw [← Functor.map_comp, limit.lift_π, Fan.mk_π_app, hlifts]

open DerivedCategory in
def derivedProduct [HasDerivedCategory C] [∀ a, (J a).IsKInjective] :
    IsLimit (Fan.mk (Qh.obj (hquot.obj (∏ᶜ J))) (fun a => Qh.map (hquot.map (Pi.π J a)))) := by
  classical
  letI := isKInjective_product J
  have bijective (T : DerivedCategory C) : Function.Bijective
      (fun f : T ⟶ Qh.obj (hquot.obj (∏ᶜ J)) =>
        fun a => f ≫ Qh.map (hquot.map (Pi.π J a))) := by
    let e := Qh.objObjPreimageIso T
    have comparison (f : Qh.obj (Qh.objPreimage T) ⟶ Qh.obj (hquot.obj (∏ᶜ J))) :
        ∃ g : Qh.objPreimage T ⟶ hquot.obj (∏ᶜ J), Qh.map g = f :=
      (CochainComplex.IsKInjective.Qh_map_bijective _ _).surjective f
    constructor
    · intro f g hfg
      obtain ⟨f', hf'⟩ := comparison (e.hom ≫ f)
      obtain ⟨g', hg'⟩ := comparison (e.hom ≫ g)
      have heq : f' = g' := (homotopyProductBijective J _).injective (funext fun a => by
        apply (CochainComplex.IsKInjective.Qh_map_bijective _ (J a)).injective
        rw [Functor.map_comp, Functor.map_comp, hf', hg', assoc, assoc]
        exact congrArg (fun k => e.hom ≫ k) (congrFun hfg a))
      exact (cancel_epi e.hom).mp (hf'.symm.trans (heq ▸ hg'))
    · intro f
      choose lifts hlifts using fun a =>
        (CochainComplex.IsKInjective.Qh_map_bijective (Qh.objPreimage T) (J a)).surjective
          (e.hom ≫ f a)
      obtain ⟨g, hg⟩ := (homotopyProductBijective J (Qh.objPreimage T)).surjective lifts
      refine ⟨e.inv ≫ Qh.map g, funext fun a => ?_⟩
      change (e.inv ≫ Qh.map g) ≫ Qh.map (hquot.map (Pi.π J a)) = f a
      have ha : g ≫ hquot.map (Pi.π J a) = lifts a := congrFun hg a
      rw [assoc, ← Functor.map_comp, ha, hlifts, Iso.inv_hom_id_assoc]
  refine Fan.IsLimit.mk _ (fun s => (bijective s.pt).surjective s.proj |>.choose) ?_ ?_
  · intro s a
    exact congrFun ((bijective s.pt).surjective s.proj |>.choose_spec) a
  · intro s m hm
    apply (bijective s.pt).injective
    exact (funext hm).trans ((bijective s.pt).surjective s.proj |>.choose_spec).symm

end

end HigherToposTheory.DerivedProperBaseChange
