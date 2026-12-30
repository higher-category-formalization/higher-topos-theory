module

public import HigherToposTheory.Chapter6.CoveringSievePlusConstruction
public import HigherToposTheory.Chapter6.RepresentableSubobjects
public import HigherToposTheory.Chapter5.AdjunctionUnit

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all HigherToposTheory.Chapter6.RepresentableSubobjects
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import all LeanFormalizations.Quasicategories.OvercategoryOpposite
import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter4.StrongRetractionColimit
import all HigherToposTheory.Chapter1.SliceNerve
import all HigherToposTheory.Chapter2.NCategories
import Mathlib.CategoryTheory.Category.Cat.Limit
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# The unit for the covering-sieve plus construction

[HTT Lemma 6.2.2.14, printed pp. 581–582](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
uses the maximal-sieve and identity-arrow sections of Remark 6.2.2.13.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge evaluatedEdge_edge)
open scoped Simplicial

universe u

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

private abbrev Slice {A : SSet.{u}} (a : A _⦋0⦌) :=
  simplicialOvercategory (SSet.const (X := Δ[0]) a)

private def sliceMap {A B : SSet.{u}} (f : A ⟶ B) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (h : f.app (op ⦋0⦌) a = b) : Slice a ⟶ Slice b :=
  simplicialOvercategoryChange (SSet.const (X := Δ[0]) a) (𝟙 _) f (by
    rw [Category.id_comp, SSet.const_comp, h])

private theorem sliceMap_probe {A B T : SSet.{u}} (f : A ⟶ B) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (h : f.app (op ⦋0⦌) a = b) (t : T ⟶ Slice a) :
    (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) b) T (t ≫ sliceMap f h)).val =
      (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a) T t).val ≫ f := by
  rw [sliceMap, simplicialOvercategoryHomEquiv_change, ← prod_id, simplicialJoinBifunctor.map_id,
    Category.id_comp]

private theorem sliceMap_projection {A B : SSet.{u}} (f : A ⟶ B) {a : A _⦋0⦌} {b : B _⦋0⦌}
    (h : f.app (op ⦋0⦌) a = b) :
    sliceMap f h ≫ simplicialOvercategoryProjection (SSet.const (X := Δ[0]) b) =
      simplicialOvercategoryProjection (SSet.const (X := Δ[0]) a) ≫ f :=
  simplicialOvercategoryChange_projection _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem slice_isPullback {X A B D : SSet.{u}} {l : X ⟶ A} {r : X ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (h : IsPullback l r f g)
    (x : X _⦋0⦌) (a : A _⦋0⦌) (b : B _⦋0⦌) (d : D _⦋0⦌)
    (hl : l.app (op ⦋0⦌) x = a) (hr : r.app (op ⦋0⦌) x = b)
    (hf : f.app (op ⦋0⦌) a = d) (hg : g.app (op ⦋0⦌) b = d) :
    IsPullback (sliceMap l hl) (sliceMap r hr) (sliceMap f hf) (sliceMap g hg) := by
  let j := sliceMap l hl
  let k := sliceMap r hr
  let s := sliceMap f hf
  let t := sliceMap g hg
  let cone {T A' : SSet.{u}} (a' : A' _⦋0⦌) (z : T ⟶ Slice a') :=
    (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a') T z).val
  have hConeComp {T A' B' : SSet.{u}} (p : A' ⟶ B') {a' : A' _⦋0⦌} {b' : B' _⦋0⦌}
      (hp : p.app (op ⦋0⦌) a' = b') (z : T ⟶ Slice a') :
      cone b' (z ≫ sliceMap p hp) = cone a' z ≫ p := sliceMap_probe p hp z
  have hConeInj {T A' : SSet.{u}} (a' : A' _⦋0⦌) :
      Function.Injective (cone (T := T) a') :=
    fun _ _ eq ↦ (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a') T).injective
      (Subtype.ext eq)
  have w : j ≫ s = k ≫ t := by
    apply hConeInj d
    change cone d (j ≫ sliceMap f hf) = cone d (k ≫ sliceMap g hg)
    rw [hConeComp, hConeComp]
    have hj := hConeComp l hl (𝟙 (Slice x))
    have hk := hConeComp r hr (𝟙 (Slice x))
    rw [Category.id_comp] at hj hk
    rw [hj, hk, Category.assoc, Category.assoc, h.w]
  refine IsPullback.mk' w (fun T F G hF hG ↦ ?_) (fun T F G hFG ↦ ?_)
  · apply hConeInj x
    apply h.hom_ext
    · exact ((hConeComp l hl F).symm.trans (congrArg (cone a) hF)).trans (hConeComp l hl G)
    · exact ((hConeComp r hr F).symm.trans (congrArg (cone b) hG)).trans (hConeComp r hr G)
  · have hcones : cone a F ≫ f = cone b G ≫ g :=
      ((hConeComp f hf F).symm.trans (congrArg (cone d) hFG)).trans (hConeComp g hg G)
    let E := h.lift (cone a F) (cone b G) hcones
    have hE : simplicialJoinInr T (Δ[0] : SSet.{u}) ≫ E = SSet.const x := by
      apply h.hom_ext
      · rw [Category.assoc, IsPullback.lift_fst, SSet.const_comp, hl]
        exact (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a) T F).property
      · rw [Category.assoc, IsPullback.lift_snd, SSet.const_comp, hr]
        exact (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) b) T G).property
    let V := (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) x) T).symm ⟨E, hE⟩
    have hV : cone x V = E := by
      simp only [V, cone, Equiv.apply_symm_apply]
    refine ⟨V, hConeInj a ?_, hConeInj b ?_⟩
    · exact (hConeComp l hl V).trans ((congrArg (· ≫ l) hV).trans (IsPullback.lift_fst _ _ _ _))
    · exact (hConeComp r hr V).trans ((congrArg (· ≫ r) hV).trans (IsPullback.lift_snd _ _ _ _))


private theorem projection_congr {K A : SSet.{u}} {p q : K ⟶ A} (e : p = q) :
    (eqToIso (congrArg simplicialOvercategory e)).hom ≫ simplicialOvercategoryProjection q =
      simplicialOvercategoryProjection p := by
  subst q
  simp

private theorem nerveSlicePoint_eq {T : Type u} [SmallCategory T] (a : (nerve T) _⦋0⦌) :
    SSet.const (X := Δ[0]) a = nervePoint (nerveEquiv a) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  change a = SSet.yonedaEquiv (SSet.yonedaEquiv.symm (nerveEquiv.symm (nerveEquiv a)))
  exact ((Equiv.apply_symm_apply _ _).trans (nerveEquiv.symm_apply_apply a)).symm

private def nerveSliceIso {T : Type u} [SmallCategory T] (a : (nerve T) _⦋0⦌) :
    Slice a ≅ nerve (Over (nerveEquiv a)) :=
  eqToIso (congrArg simplicialOvercategory (nerveSlicePoint_eq a)) ≪≫ nerveOvercategoryIso T (nerveEquiv a)

private theorem nerveOvercategoryIso_overForget {T : Type u} [SmallCategory T] (x : T) :
    (nerveOvercategoryIso T x).hom ≫ nerveMap (Over.forget x) =
      simplicialOvercategoryProjection (nervePoint x) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro t
  exact nerveOvercategoryIso_projection_app x n t

private theorem nerveSliceIso_overForget {T : Type u} [SmallCategory T] (a : (nerve T) _⦋0⦌) :
    (nerveSliceIso a).hom ≫ nerveMap (Over.forget (nerveEquiv a)) =
      simplicialOvercategoryProjection (SSet.const (X := Δ[0]) a) := by
  rw [nerveSliceIso, Iso.trans_hom, Category.assoc, nerveOvercategoryIso_overForget]
  exact projection_congr (nerveSlicePoint_eq a)


private theorem overVertexEdge_sliceMap {A B : SSet.{u}} (f : A ⟶ B)
    {a : A _⦋0⦌} {b : B _⦋0⦌} (h : f.app (op ⦋0⦌) a = b) (v : Slice a _⦋0⦌) :
    overVertexEdge b ((sliceMap f h).app (op ⦋0⦌) v) = overVertexEdge a v ≫ f := by
  unfold overVertexEdge
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
    Category.assoc]
  have hs : SSet.yonedaEquiv.symm ((sliceMap f h).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm v ≫ sliceMap f h := (SSet.yonedaEquiv_symm_comp _ _).symm
  rw [hs, sliceMap_probe]

private theorem overcategoryVertexEquiv_congr {K A : SSet.{u}} {p q : K ⟶ A} (h : p = q)
    (v : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv q
      ((eqToIso (congrArg simplicialOvercategory h)).hom.app (op ⦋0⦌) v)).val =
      (simplicialOvercategoryVertexEquiv p v).val := by
  subst q
  rfl

private theorem overcategorySimplexEquiv_zero_val {K A : SSet.{u}} (p : K ⟶ A)
    (v : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategorySimplexEquiv p ⦋0⦌ v).val =
      (simplicialOvercategoryVertexEquiv p v).val := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryHomEquiv_stdSimplex,
    simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem nerveSliceIso_object_arrow {T : Type u} [SmallCategory T]
    (a : (nerve T) _⦋0⦌) (v : Slice a _⦋0⦌) :
    Arrow.mk (nerveEquiv ((nerveSliceIso a).hom.app (op ⦋0⦌) v)).hom =
      ComposableArrows.arrowEquiv (SSet.yonedaEquiv (overVertexEdge a v)) := by
  let f := (simplicialOvercategoryVertexEquiv (SSet.const (X := Δ[0]) a) v).val
  let F := joinedArrowsEquiv T 0 f
  have ha : F.right = nerveEquiv a := by
    apply (joinedArrowsEquiv_restriction (nerveEquiv a) 0 f).1
    rw [← nerveSlicePoint_eq]
    exact (simplicialOvercategoryVertexEquiv (SSet.const (X := Δ[0]) a) v).property
  change _ = Arrow.mk F.hom
  let v' := (eqToIso (congrArg simplicialOvercategory (nerveSlicePoint_eq a))).hom.app (op ⦋0⦌) v
  let p := nervePoint (nerveEquiv a)
  have hF : (joinedArrowsEquiv T 0) (simplicialOvercategorySimplexEquiv p ⦋0⦌ v').val = F := by
    rw [overcategorySimplexEquiv_zero_val]
    exact congrArg (joinedArrowsEquiv T 0) (overcategoryVertexEquiv_congr (nerveSlicePoint_eq a) v)
  let s : {D : ComposableArrows T (0+1) // D.right = nerveEquiv a} := ⟨F, ha⟩
  have hsub : ((joinedArrowsEquiv T 0).subtypeEquiv (joinedArrowsEquiv_restriction (nerveEquiv a) 0))
      (simplicialOvercategorySimplexEquiv p ⦋0⦌ v') = s := Subtype.ext hF
  change Arrow.mk
    (nerveEquiv ((endingArrowsEquiv T (nerveEquiv a) 0).trans (terminatingSliceEquiv (nerveEquiv a))
      (((joinedArrowsEquiv T 0).subtypeEquiv (joinedArrowsEquiv_restriction (nerveEquiv a) 0))
        (simplicialOvercategorySimplexEquiv p ⦋0⦌ v')))).hom = _
  rw [hsub]
  have hcalc (w : T) (hw : F.right = w) :
      Arrow.mk (nerveEquiv (((endingArrowsEquiv T w 0).trans
        (terminatingSliceEquiv w)) ⟨F, hw⟩)).hom = Arrow.mk F.hom := by
    subst w
    change Arrow.mk (F.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) ≫ eqToHom rfl) = Arrow.mk F.hom
    rw [eqToHom_refl, Category.comp_id]
  exact hcalc _ _


private theorem over_obj_ext {T : Type u} [SmallCategory T] {t : T} {x y : Over t}
    (h : Arrow.mk x.hom = Arrow.mk y.hom) : x = y := by
  rcases x with ⟨x, ⟨⟩, f⟩
  rcases y with ⟨y, ⟨⟩, g⟩
  have hxy : x = y := congrArg Arrow.left h
  subst y
  have hfg := (Arrow.mk_inj _ _).1 h
  change f = g at hfg
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveOverHom_ext {T : Type u} [SmallCategory T] {t : T} {K : SSet.{u}}
    {f g : K ⟶ nerve (Over t)}
    (hproj : f ≫ nerveMap (Over.forget t) = g ≫ nerveMap (Over.forget t))
    (h₀ : ∀ a : K _⦋0⦌, f.app (op ⦋0⦌) a = g.app (op ⦋0⦌) a) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro v
  let F : ComposableArrows (Over t) n := f.app (op ⦋n⦌) v
  let G : ComposableArrows (Over t) n := g.app (op ⦋n⦌) v
  have hh : F ⋙ Over.forget t = G ⋙ Over.forget t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hproj (op ⦋n⦌)) v
  have hObj (i : Fin (n + 1)) : F.obj i = G.obj i := by
    let m : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ i
    have hNatF := f.naturality_apply m.op v
    have hNatG := g.naturality_apply m.op v
    have hVertex : (nerve (Over t)).map m.op F = (nerve (Over t)).map m.op G :=
      hNatF.symm.trans ((h₀ _).trans hNatG)
    exact congrArg nerveEquiv hVertex
  refine CategoryTheory.Functor.ext hObj ?_
  intro x y a
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.eqToHom_left]
  exact CategoryTheory.Functor.congr_hom hh a


private theorem nerveMap_composition {A B D : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory D] (f : A ⥤ B) (g : B ⥤ D) :
    nerveMap (f ⋙ g) = nerveMap f ≫ nerveMap g :=
  nerveFunctor.map_comp (show Cat.of A ⟶ Cat.of B from Cat.Hom.ofFunctor f)
    (show Cat.of B ⟶ Cat.of D from Cat.Hom.ofFunctor g)

set_option backward.isDefEq.respectTransparency false in
private theorem nerveSliceIso_natural {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (a : (nerve A) _⦋0⦌) :
    sliceMap (nerveMap F) (a := a) rfl ≫ (nerveSliceIso ((nerveMap F).app (op ⦋0⦌) a)).hom =
      (nerveSliceIso a).hom ≫ nerveMap (Over.post (X := nerveEquiv a) F) := by
  let b : (nerve B) _⦋0⦌ := (nerveMap F).app (op ⦋0⦌) a
  let j := sliceMap (nerveMap F) (a := a) (b := b) rfl
  let e := nerveSliceIso a
  let k := nerveSliceIso b
  let P := Over.post (X := nerveEquiv a) F
  have hPost : P ⋙ Over.forget (nerveEquiv b) = Over.forget (nerveEquiv a) ⋙ F := rfl
  change j ≫ k.hom = e.hom ≫ nerveMap P
  apply nerveOverHom_ext
  · rw [Category.assoc, Category.assoc, nerveSliceIso_overForget, ← nerveMap_composition,
      hPost, nerveMap_composition, ← Category.assoc, nerveSliceIso_overForget]
    exact sliceMap_projection (nerveMap F) rfl
  · intro t
    apply nerveEquiv.injective
    apply over_obj_ext
    have hL := nerveSliceIso_object_arrow b (j.app (op ⦋0⦌) t)
    have hR := nerveSliceIso_object_arrow a t
    change Arrow.mk (nerveEquiv (k.hom.app (op ⦋0⦌) (j.app (op ⦋0⦌) t))).hom =
      (Functor.mapArrow F).obj (Arrow.mk (nerveEquiv (e.hom.app (op ⦋0⦌) t)).hom)
    rw [hL, hR, overVertexEdge_sliceMap, SSet.yonedaEquiv_comp]
    rfl


private theorem nerveFullInclusion_app_injective {T : Type u} [SmallCategory T]
    (P : ObjectProperty T) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((nerveMap P.ι).app d) := by
  intro x y h
  change x ⋙ P.ι = y ⋙ P.ι at h
  refine CategoryTheory.Functor.ext (fun i ↦
    ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.congr_obj h i)) ?_
  intro i j f
  apply P.ι.map_injective
  have w := CategoryTheory.Functor.congr_hom h f
  change P.ι.map (x.map f) = eqToHom (CategoryTheory.Functor.congr_obj h i) ≫
    P.ι.map (y.map f) ≫ eqToHom (CategoryTheory.Functor.congr_obj h j).symm at w
  simpa only [Functor.map_comp, eqToHom_map] using w

private instance {T : Type u} [SmallCategory T] (P : ObjectProperty T) :
    Mono (nerveMap P.ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  exact (mono_iff_injective _).2 (nerveFullInclusion_app_injective P d)

private def nerveFullSelected {K : SSet.{u}} {T : Type u} [SmallCategory T]
    (f : K ⟶ nerve T) (P : ObjectProperty T) : ObjectProperty K.HomotopyCategory :=
  fun x ↦ P (nerveEquiv (f.app (op ⦋0⦌) (HomotopyCategory.objEquiv x)))

private theorem nerve_vertex_app {K : SSet.{u}} {T : Type u} [SmallCategory T]
    (f : K ⟶ nerve T) {d : SimplexCategoryᵒᵖ} (x : K.obj d)
    (v : ⦋0⦌ ⟶ d.unop) :
    (f.app d x).obj (v.toOrderHom 0) = nerveEquiv (f.app (op ⦋0⦌) (K.map v.op x)) := by
  have h := congrArg nerveEquiv (f.naturality_apply v.op x)
  exact h.symm

private def nerveFullPullbackLift {K : SSet.{u}} {T : Type u} [SmallCategory T]
    (f : K ⟶ nerve T) (P : ObjectProperty T) :
    (fullSubcategory K (nerveFullSelected f P) : SSet.{u}) ⟶ nerve P.FullSubcategory where
  app d := TypeCat.ofHom fun x ↦ P.lift (f.app d x.1) fun i ↦ by
    let v := SimplexCategory.const ⦋0⦌ d.unop i
    exact (nerve_vertex_app f x.1 v).symm ▸ x.2 v
  naturality {d e} g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nerveFullInclusion_app_injective P e
    exact f.naturality_apply g x.1

private theorem nerveFullPullback_isPullback {K : SSet.{u}} {T : Type u} [SmallCategory T]
    (f : K ⟶ nerve T) (P : ObjectProperty T) :
    IsPullback (fullSubcategory K (nerveFullSelected f P)).ι (nerveFullPullbackLift f P)
      f (nerveMap P.ι) := by
  let A := fullSubcategory K (nerveFullSelected f P)
  let l := nerveFullPullbackLift f P
  have h : A.ι ≫ f = l ≫ nerveMap P.ι := rfl
  let lift : ∀ s : PullbackCone f (nerveMap P.ι), s.pt ⟶ A := fun s ↦ SSet.Subcomplex.lift s.fst (by
    rintro d _ ⟨x, rfl⟩ v
    change P (nerveEquiv (f.app (op ⦋0⦌) (K.map v.op (s.fst.app d x))))
    rw [← nerve_vertex_app]
    have h := congrArg (fun k : s.pt ⟶ nerve T ↦ k.app d x) s.condition
    change f.app d (s.fst.app d x) = (nerveMap P.ι).app d (s.snd.app d x) at h
    rw [h]
    exact ((s.snd.app d x).obj (v.toOrderHom 0)).property)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk h lift (fun _ ↦ rfl) ?_ ?_)
  · intro s
    apply (cancel_mono (nerveMap P.ι)).mp
    rw [Category.assoc, ← h, ← Category.assoc]
    exact s.condition
  · intro s m hm _
    exact (cancel_mono A.ι).mp hm


section MappingMate

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

local instance : X.op.Quasicategory := HigherToposTheory.quasicategory_op
local instance : Y.op.Quasicategory := HigherToposTheory.quasicategory_op

set_option backward.isDefEq.respectTransparency false in
private theorem unit_restriction_mate {L : X ⟶ Y} {R : Y ⟶ X} (η : AdjunctionUnitTransformation L R)
    (S : X ⟶ Y) (a : X _⦋0⦌) (b : Y _⦋0⦌) :
    toKanHomotopyCategory.map (η.mappingSpaceComparison a b) ≫
      toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map S)
        (opObjEquiv.symm (R.app (op ⦋0⦌) b)) (opObjEquiv.symm a)) =
    toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map R ≫ opFunctor.map S)
        (opObjEquiv.symm b) (opObjEquiv.symm (L.app (op ⦋0⦌) a))) ≫
      toKanHomotopyCategory.map (rightMappingSpacePostcompose
        ((opFunctor.map S).app (op ⦋0⦌) (opObjEquiv.symm (R.app (op ⦋0⦌) b)))
        ((opEdge (η.component a)).map (opFunctor.map S))) := by
  let r := opFunctor.map R
  let s := opFunctor.map S
  let x : Y.op _⦋0⦌ := opObjEquiv.symm b
  let y : Y.op _⦋0⦌ := opObjEquiv.symm (L.app (op ⦋0⦌) a)
  let e := opEdge (η.component a)
  let K := toKanHomotopyCategory.{u}
  have hNat := rightMappingSpacePostcompose_naturality_in_homotopyCategory s
    (r.app (op ⦋0⦌) x) e
  change K.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap r x y ≫ rightMappingSpacePostcompose
    (r.app (op ⦋0⦌) x) e) ≫ K.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap s (r.app (op ⦋0⦌) x) (opObjEquiv.symm a)) = _
  rw [K.map_comp, Category.assoc, ← hNat, ← Category.assoc, ← K.map_comp]
  exact congrArg (fun k ↦ K.map k ≫ K.map (rightMappingSpacePostcompose
    (s.app (op ⦋0⦌) (r.app (op ⦋0⦌) x)) (e.map s)))
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp r s x y).symm


end MappingMate

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

private abbrev ordinaryJ := infinityGrothendieckTopologyEquivHomotopy C J

private def maximalCoverFunctor : C.HomotopyCategory ⥤ CovCat (ordinaryJ J) where
  obj x := ⟨x, ⊤, (ordinaryJ J).top_mem x⟩
  map f := ⟨f, by intro Z g hg; trivial⟩
  map_id _ := CovCat.Hom.ext rfl
  map_comp _ _ := CovCat.Hom.ext rfl

private theorem maximalCoverFunctor_forget :
    maximalCoverFunctor J ⋙ CovCat.forget (ordinaryJ J) = 𝟭 C.HomotopyCategory := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCover_comm :
    (𝟙 C) ≫ nerveAdjunction.unit.app C =
      (nerveAdjunction.unit.app C ≫ nerveMap (maximalCoverFunctor J)) ≫
        nerveMap (CovCat.forget (ordinaryJ J)) := by
  have h : nerveMap (maximalCoverFunctor J) ≫ nerveMap (CovCat.forget (ordinaryJ J)) =
      𝟙 (nerve C.HomotopyCategory) := by
    let A := Cat.of C.HomotopyCategory
    let B := Cat.of (CovCat (ordinaryJ J))
    let f : A ⟶ B := Cat.Hom.ofFunctor (maximalCoverFunctor J)
    let g : B ⟶ A := Cat.Hom.ofFunctor (CovCat.forget (ordinaryJ J))
    change nerveFunctor.map f ≫ nerveFunctor.map g = 𝟙 (nerveFunctor.obj A)
    rw [← nerveFunctor.map_comp]
    have hcomp : f ≫ g = 𝟙 A := rfl
    rw [hcomp, nerveFunctor.map_id]
  let η : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
  change (𝟙 C) ≫ η = (η ≫ nerveMap (maximalCoverFunctor J)) ≫ _
  rw [Category.id_comp, Category.assoc, h, Category.comp_id]

/-- The maximal-sieve section of the actual cover projection. -/
def maximalCoverSection : C ⟶ covInfinityCat J :=
  pullback.lift (𝟙 C) (nerveAdjunction.unit.app C ≫ nerveMap (maximalCoverFunctor J))
    (maximalCover_comm J)

@[reassoc]
theorem maximalCoverSection_covForget : maximalCoverSection J ≫ covForget J = 𝟙 C :=
  pullback.lift_fst _ _ _

private theorem maximalCoverSection_snd :
    maximalCoverSection J ≫
        pullback.snd (nerveAdjunction.unit.app C) (nerveMap (CovCat.forget (ordinaryJ J))) =
      nerveAdjunction.unit.app C ≫ nerveMap (maximalCoverFunctor J) :=
  pullback.lift_snd _ _ _

/-- Every arrow to a vertex belongs to the sieve of its maximal cover. -/
theorem maximalCoverSection_chosenCover (x : C _⦋0⦌) :
    (chosenCover J ((maximalCoverSection J).app (op ⦋0⦌) x)).sieve = ⊤ := by
  change (CovCat.sieve (nerveEquiv (((maximalCoverSection J ≫
    pullback.snd (nerveAdjunction.unit.app C) (nerveMap (CovCat.forget (ordinaryJ J)))).app (op ⦋0⦌)) x))) = ⊤
  rw [maximalCoverSection_snd]
  rfl

private def identityArrow : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  MonoidalClosed.curry (snd (Δ[1] : SSet.{u}) C)

omit [C.Quasicategory] in
@[reassoc]
private theorem identityArrow_endpoint (i : Fin 2) : identityArrow ≫ arrowEndpoint C i = 𝟙 C := by
  rw [identityArrow, curry_arrowEndpoint]
  exact CartesianMonoidalCategory.lift_snd _ _

private def identityCoverPair : C ⟶ arrowPullback J :=
  pullback.lift identityArrow (maximalCoverSection J) (by
    rw [identityArrow_endpoint, maximalCoverSection_covForget])

private theorem identityCoverPair_snd :
    identityCoverPair J ≫ pullback.snd (arrowEndpoint C 1) (covForget J) =
      maximalCoverSection J :=
  pullback.lift_snd _ _ _

/-- The identity-arrow section, retaining the maximal-sieve coordinate. -/
def identityArrowSection : C ⟶ plusSite J :=
  Subcomplex.lift (identityCoverPair J) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let a := (identityCoverPair J).app (op ⦋0⦌) x
    change arrowInCover J a
    have h : cover J a = (maximalCoverSection J).app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (identityCoverPair_snd J) (op ⦋0⦌)) x
    have hmax : (chosenCover J (cover J a)).sieve = ⊤ := by
      rw [h]
      exact maximalCoverSection_chosenCover J x
    unfold arrowInCover
    rw [hmax]
    trivial)

/-- Projecting the identity-arrow section keeps the actual maximal-cover section. -/
@[reassoc]
theorem identityArrowSection_projection :
    identityArrowSection J ≫ projection J = maximalCoverSection J := by
  rw [projection, ← Category.assoc, identityArrowSection, Subcomplex.lift_ι]
  exact pullback.lift_snd _ _ _

/-- Source evaluation of the identity-arrow section is the identity. -/
@[reassoc]
theorem identityArrowSection_source :
    identityArrowSection J ≫ source J = 𝟙 C := by
  rw [source, ← Category.assoc, identityArrowSection, Subcomplex.lift_ι, ← Category.assoc,
    identityCoverPair, pullback.lift_fst, identityArrow_endpoint]

omit [C.Quasicategory] in
private theorem identityArrow_edge (x : C _⦋0⦌) :
    (evaluatedEdge (identityArrow.app (op ⦋0⦌) x)).edge = (Edge.id x).edge := by
  rw [evaluatedEdge_edge]
  have h : ((Δ[1] : SSet.{u}) ◁ identityArrow) ≫ (ihom.ev Δ[1]).app C = snd Δ[1] C :=
    whiskerLeft_curry_ihom_ev_app _ _ _
  let p : ((Δ[1] : SSet.{u}) ⊗ C) _⦋1⦌ :=
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.intervalEdge.edge, (Edge.id x).edge)
  have hApp := congrArg (fun k : (Δ[1] : SSet.{u}) ⊗ C ⟶ C ↦ k.app (op ⦋1⦌) p) h
  change ((ihom.ev Δ[1]).app C).app (op ⦋1⦌)
    (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.intervalEdge.edge,
      identityArrow.app (op ⦋1⦌) ((Edge.id x).edge)) = (Edge.id x).edge at hApp
  simpa only [Edge.id_edge, SSet.σ_naturality_apply] using hApp

/-- The actual arrow of the section is the identity simplex at the input. -/
theorem identityArrowSection_edge (x : C _⦋0⦌) :
    (evaluatedEdge (arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌)
      ((identityArrowSection J).app (op ⦋0⦌) x)))).edge = (Edge.id x).edge := by
  have h : identityArrowSection J ≫ (fullSubcategory _ (objects J)).ι ≫
      pullback.fst (arrowEndpoint C 1) (covForget J) = identityArrow := by
    rw [← Category.assoc, identityArrowSection, Subcomplex.lift_ι, identityCoverPair, pullback.lift_fst]
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x
  change arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌)
    ((identityArrowSection J).app (op ⦋0⦌) x)) = identityArrow.app (op ⦋0⦌) x at hx
  rw [hx, identityArrow_edge]

omit [C.Quasicategory] in
private theorem restrict_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    restrict (f ≫ g) = restrict g ≫ restrict f := by
  simp only [restrict, Functor.map_comp, pre_map, NatTrans.comp_app]
  rfl

omit [C.Quasicategory] in
private theorem restrict_id (A : SSet.{u}) : restrict (𝟙 A) = 𝟙 (presheaves A) := by
  simp [restrict]
  rfl

/-- Restriction to the maximal covers undoes pullback from the original site. -/
@[reassoc]
theorem forgetRestriction_maximalCoverSection :
    forgetRestriction J ≫ restrict (maximalCoverSection J) = 𝟙 (presheaves C) := by
  rw [← restrict_comp, maximalCoverSection_covForget, restrict_id]

/-- The section of the plus site restricts the source presheaf to itself. -/
@[reassoc]
theorem sourceRestriction_identityArrowSection :
    sourceRestriction J ≫ restrict (identityArrowSection J) = 𝟙 (presheaves C) := by
  rw [← restrict_comp, identityArrowSection_source, restrict_id]

/-- Restriction through the identity arrows agrees with restriction to maximal covers. -/
@[reassoc]
theorem projectionRestriction_identityArrowSection :
    projectionRestriction J ≫ restrict (identityArrowSection J) = restrict (maximalCoverSection J) := by
  rw [← restrict_comp, identityArrowSection_projection]


/-- The unit of the reviewed left adjoint `ρ!` and literal restriction `ρ⁎`. -/
def forgetAdjunctionUnit :
    {η : AdjunctionUnitTransformation (forgetLeftExtension J) (forgetRestriction J) // η.IsUnit} :=
  let h := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (forgetLeftExtension J) (forgetRestriction J)).1 (forgetLeftExtension_isLeftAdjoint J)
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- The original comma simplicial set of maps from maximal covers to `y`. -/
abbrev maximalCoverComma (y : (covInfinityCat J) _⦋0⦌) :=
  pullback (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)) (maximalCoverSection J)

/-- The original covering sieve corresponding to this vertex of the cover site. -/
def originalCover (y : (covInfinityCat J) _⦋0⦌) :
    InfinitySieve (RepresentableSubobjects.pointSlice ((covForget J).app (op ⦋0⦌) y)) :=
  sieveEquivObjectSieve _ ((chosenCover J y).sieve.pullback
    (eqToHom (chosenCover_obj J y).symm))

/-- An ordinary arrow out of a maximal cover is available exactly when it
lies in the selected target sieve. Both directions preserve its underlying map. -/
private def maximalCoverHomEquiv (x : C.HomotopyCategory) (y : CovCat (ordinaryJ J)) :
    ((maximalCoverFunctor J).obj x ⟶ y) ≃ {f : x ⟶ y.obj // y.sieve f} where
  toFun f := ⟨f.hom, by
    let d : x ⟶ y.obj := f.hom
    have h : y.sieve (𝟙 x ≫ d) :=
      f.le_pullback (𝟙 x) (show (⊤ : Sieve x) (𝟙 x) from trivial)
    exact Eq.mp (congrArg (fun k : x ⟶ y.obj ↦ y.sieve k) (Category.id_comp d)) h⟩
  invFun f := ⟨f.val, by
    intro z a _
    exact y.sieve.downward_closed f.property a⟩
  left_inv f := CovCat.Hom.ext rfl
  right_inv f := Subtype.ext rfl

private theorem ordinaryCover_of_eq {c : C _⦋0⦌} (y : CovCat (ordinaryJ J))
    (h : y.obj = HomotopyCategory.mk c) :
    sieveEquivObjectSieve c (y.sieve.pullback (eqToHom h.symm)) ∈ J.sieves c := by
  rcases y with ⟨x, S, hS⟩
  change x = HomotopyCategory.mk c at h
  subst x
  change sieveEquivObjectSieve c S ∈ J.sieves c at hS
  simpa only [eqToHom_refl, Sieve.pullback_id] using hS

/-- The chosen original sieve is covering in the given topology. -/
theorem originalCover_mem (y : (covInfinityCat J) _⦋0⦌) :
    originalCover J y ∈ J.sieves ((covForget J).app (op ⦋0⦌) y) :=
  ordinaryCover_of_eq J (chosenCover J y) (chosenCover_obj J y)

/-- The actual monomorphisms into representables selected by the original
Grothendieck topology. The same-universe lift is the presentation used by
the representable-subobject equivalence. -/
def CoveringMonomorphisms :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, u + 1} C) :=
  {f | ∃ (c : C _⦋0⦌) (F : (PresheafAmbient.presheaves.{u, u + 1} C) _⦋0⦌)
    (i : Edge F (RepresentableSubobjects.representable.{u, u + 1} c))
    (hi : IsMonomorphism i),
      f = SSet.yonedaEquiv.symm i.edge ∧
        (RepresentableSubobjects.subobjectsEquivSieve c
          (RepresentableSubobjects.ofMonomorphism i hi)) ∈ J.sieves c}

/-- HTT Definition 6.2.2.6 on the covering monomorphisms used by the plus
construction. The tested presheaf is the original `G`, transported to the
same-universe presentation of the representable-subobject theorem. -/
def IsSheaf (G : (presheaves C) _⦋0⦌) : Prop :=
  LocalEquivalences.IsLocal (CoveringMonomorphisms J) (ULift.up G)

private theorem overcategoryVertex_overVertexEdgeStruct {A : SSet.{u}} (a : A _⦋0⦌) (x : Slice a _⦋0⦌) :
    overcategoryVertex (overVertexEdgeStruct a x) = x := by
  apply (simplicialOvercategoryVertexEquiv (SSet.const (X := Δ[0]) a)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (overVertexEdge a x)) = _
  rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]

open RepresentableSubobjects in
/-- The actual arrow presented by the characteristic colimit of a covering
sieve is one of the original maps tested by sheaf locality. -/
theorem characteristicArrow_mem_coveringMonomorphisms
    (c : C _⦋0⦌) (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    overVertexEdge (representable.{u, u + 1} c) (characteristicApex.{u, u + 1} c S) ∈
      CoveringMonomorphisms J := by
  let a := representable.{u, u + 1} c
  let U := characteristicApex.{u, u + 1} c S
  let i := overVertexEdgeStruct a U
  have hU : overcategoryVertex i = U := overcategoryVertex_overVertexEdgeStruct a U
  have hi : IsMonomorphism i := by
    apply (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) i).2
    rw [hU]
    exact characteristicApex_isTruncatedObject c S
  have hSub : ofMonomorphism i hi = ofSieve.{u, u + 1} c S := by
    unfold ofMonomorphism ofSieve
    exact congrArg (Quotient.mk _) (Subtype.ext hU)
  refine ⟨c, _, i, hi, ?_, ?_⟩
  · exact (Equiv.symm_apply_apply _ _).symm
  · rw [hSub]
    change toSieve c (ofSieve.{u, u + 1} c S) ∈ J.sieves c
    rwa [toSieve_ofSieve]

open RepresentableSubobjects in
private def characteristicSourceCone (c : C _⦋0⦌) (S : ObjectSieve c) :=
  (characteristicCone.{u, u + 1} c S).val ≫ representableSliceProjection.{u, u + 1} c

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
open RepresentableSubobjects in
omit [C.Quasicategory] in
private theorem characteristicSourceCone_isColimit (c : C _⦋0⦌) (S : ObjectSieve c) :
    IsColimitDiagram (characteristicSourceCone c S) := by
  let D := ((liftSieve.{u, u + 1} S).subcomplex : SSet.{u + 1})
  let : FunctorToTypes.Small.{u} D := liftedSieve_small S
  let q := (characteristicCone.{u, u + 1} c S).val
  let p := SSet.const (X := Δ[0]) (representable.{u, u + 1} c)
  let π := representableSliceProjection.{u, u + 1} c
  obtain ⟨r, hr, hColim⟩ := ambientPresheaves_admitsSmallColimits.{u, u + 1} C (K := D)
    ((simplicialRightConeDiagram.app D ≫ q) ≫ π)
  let v := (simplicialUndercategoryVertexEquiv ((simplicialRightConeDiagram.app D ≫ q) ≫ π)).symm ⟨r, hr⟩
  have hv : IsInfinityColimit ((simplicialRightConeDiagram.app D ≫ q) ≫ π) v := by
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    simpa only [v, Equiv.apply_symm_apply] using hColim
  exact (isColimitDiagram_iff_isColimitDiagram_comp_projection p q ⟨v, hv⟩).1
    (characteristicCone.{u, u + 1} c S).property.2

/-- The original cocone consists of the chosen arrows of the sieve into `c`. -/
private def sieveCocone (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightCone (S.subcomplex : SSet.{u}) ⟶ C :=
  (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) c) _ S.subcomplex.ι).val

omit [C.Quasicategory] in
private theorem sieveCocone_point (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConePoint.app (S.subcomplex : SSet.{u}) ≫ sieveCocone c S = SSet.const c :=
  (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) c) _ S.subcomplex.ι).property

omit [C.Quasicategory] in
private theorem sieveCocone_diagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConeDiagram.app (S.subcomplex : SSet.{u}) ≫ sieveCocone c S =
      S.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const (X := Δ[0]) c) :=
  (simplicialOvercategoryProjection_homEquiv (SSet.const (X := Δ[0]) c) S.subcomplex.ι).symm

/-- The actual cone of a presheaf on the opposite of the original sieve diagram. -/
def sieveValueCone (G : (presheaves C) _⦋0⦌) (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (S.subcomplex : SSet.{u}).op) ⟶ spaces.{u} :=
  (printedYonedaLiftedConeIso (S.subcomplex : SSet.{u}).op).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map (oppositeCoconeDiagram (sieveCocone c S)) ≫
    presheaves.vertexEquiv C G

section RepresentedSieve

open scoped CategoryTheory.Prod
open LeanFormalizations.Quasicategories (IsFinal simplicialJoinAssociator
  simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator
  simplicialJoinMapInr_comp_associator)


private theorem bookPointJoinIso_eq :
    simplicialJoinStdIso.{u} 0 0 = LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0 := by
  apply Iso.ext
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · exact (simplicialJoinStdIso_inl 0 0).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
  · exact (simplicialJoinStdIso_inr 0 0).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm

private def rightIntervalReassociate (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin (simplicialRightCone K) Δ[0] :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv) ≫
    (simplicialJoinAssociator K Δ[0] Δ[0]).inv

set_option backward.isDefEq.respectTransparency false in
private theorem rightInterval_endpoint_zero :
    stdSimplex.δ (1 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  apply congrArg SSet.stdSimplex.map
  ext j
  fin_cases j
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rightInterval_endpoint_one :
    stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
        LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  apply congrArg SSet.stdSimplex.map
  ext j
  fin_cases j
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rightIntervalReassociate_zero (K : SSet.{u}) :
    joinIntervalConeInclusion K 0 ≫ rightIntervalReassociate K =
        LeanFormalizations.Quasicategories.simplicialJoinInl (simplicialRightCone K) Δ[0] := by
  apply (cancel_mono (simplicialJoinAssociator K Δ[0] Δ[0]).hom).1
  rw [rightIntervalReassociate, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ha : LeanFormalizations.Quasicategories.simplicialJoinInl (simplicialRightCone K) Δ[0] ≫
      (simplicialJoinAssociator K Δ[0] Δ[0]).hom =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0]) :=
    simplicialJoinInl_comp_associator K Δ[0] Δ[0]
  rw [ha]
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv) = _
  rw [← Functor.map_comp, prod_comp, Category.id_comp, rightInterval_endpoint_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem rightIntervalReassociate_one (K : SSet.{u}) :
    joinIntervalConeInclusion K 1 ≫ rightIntervalReassociate K =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] ×ₘ 𝟙 Δ[0]) := by
  apply (cancel_mono (simplicialJoinAssociator K Δ[0] Δ[0]).hom).1
  rw [rightIntervalReassociate, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    simplicialJoinMapInl_comp_associator]
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 K ×ₘ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv) = _
  rw [← Functor.map_comp, prod_comp, Category.id_comp, rightInterval_endpoint_one]

set_option backward.isDefEq.respectTransparency false in
private theorem rightIntervalReassociate_apex (K : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[1] : SSet.{u}) ≫ rightIntervalReassociate K =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ×ₘ 𝟙 Δ[0]) := by
  apply (cancel_mono (simplicialJoinAssociator K Δ[0] Δ[0]).hom).1
  rw [rightIntervalReassociate, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, simplicialJoinMapInr_comp_associator, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private def sliceConeJoinInterval {K D : SSet.{u}} (a : D _⦋0⦌) (q : simplicialRightCone K ⟶ Slice a) :
    LeanFormalizations.Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ D :=
  rightIntervalReassociate K ≫ (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a) _ q).val

set_option backward.isDefEq.respectTransparency false in
private theorem sliceConeJoinInterval_zero {K D : SSet.{u}} (a : D _⦋0⦌)
    (q : simplicialRightCone K ⟶ Slice a) :
    joinIntervalConeInclusion K 0 ≫ sliceConeJoinInterval a q =
        q ≫ simplicialOvercategoryProjection (SSet.const (X := Δ[0]) a) := by
  rw [sliceConeJoinInterval, ← Category.assoc, rightIntervalReassociate_zero]
  exact (simplicialOvercategoryProjection_homEquiv _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem sliceConeJoinInterval_one {K D : SSet.{u}} (a : D _⦋0⦌)
    (q : simplicialRightCone K ⟶ Slice a) :
    joinIntervalConeInclusion K 1 ≫ sliceConeJoinInterval a q =
        (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a) _
          (simplicialRightConeDiagram.app K ≫ q)).val := by
  rw [sliceConeJoinInterval, ← Category.assoc, rightIntervalReassociate_one,
    simplicialOvercategoryHomEquiv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sliceConeJoinInterval_apex {K D : SSet.{u}} (a : D _⦋0⦌)
    (q : simplicialRightCone K ⟶ Slice a) :
    LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[1] ≫ sliceConeJoinInterval a q =
      overVertexEdge a (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) := by
  rw [sliceConeJoinInterval, ← Category.assoc, rightIntervalReassociate_apex, Category.assoc,
    overVertexEdge, simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
    simplicialOvercategoryHomEquiv_naturality, bookPointJoinIso_eq]
  rfl


private abbrev joinIntervalLimitConeInclusion (K : SSet.{u}) (i : Fin 2) :
    simplicialLeftCone K ⟶ simplicialJoin (Δ[1] : SSet.{u}) K :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (stdSimplex.δ i.rev ×ₘ 𝟙 K)

private theorem limitConeVertex_joinInterval {K D : SSet.{u}} {d : K ⟶ D}
    (z : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory d) (i : Fin 2) :
    (simplicialOvercategoryVertexEquiv d (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z))).val =
      joinIntervalLimitConeInclusion K i ≫ (simplicialOvercategoryHomEquiv d Δ[1] z).val := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
  exact simplicialOvercategoryHomEquiv_naturality d (stdSimplex.δ i.rev) z

set_option backward.isDefEq.respectTransparency false in
private theorem limitCones_iff_of_joinedApexEquivalence {K D : SSet.{u}} [D.Quasicategory]
    (q : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ D)
    (h : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ q))))) :
    IsLimitDiagram (joinIntervalLimitConeInclusion K 0 ≫ q) ↔
      IsLimitDiagram (joinIntervalLimitConeInclusion K 1 ≫ q) := by
  let d := simplicialJoinInr Δ[1] K ≫ q
  let z := (simplicialOvercategoryHomEquiv d Δ[1]).symm ⟨q, rfl⟩
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let e := Edge.mk' (SSet.yonedaEquiv z)
  have hProj := simplicialOvercategoryProjection_homEquiv d z
  rw [Equiv.apply_symm_apply] at hProj
  have hMap : (e.map (simplicialOvercategoryProjection d)).edge =
      SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ q) := by
    change (simplicialOvercategoryProjection d).app _ (SSet.yonedaEquiv z) = _
    rw [← SSet.yonedaEquiv_comp, hProj]
  have he : IsIso (HomotopyCategory.homMk e) := by
    apply isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection d)
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 h
    exact ⟨inv.ofEq hMap.symm⟩
  have hAt (i : Fin 2) :
      IsInfinityLimit d (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ z)) ↔
        IsLimitDiagram (joinIntervalLimitConeInclusion K i ≫ q) := by
    rw [isInfinityLimit_iff_isLimitDiagram, limitConeVertex_joinInterval, Equiv.apply_symm_apply]
  refine (hAt 0).symm.trans (Iff.trans ?_ (hAt 1))
  change IsFinal _ _ ↔ IsFinal _ _
  rw [← SimplicialMap.isHFinal_iff_isFinal, ← SimplicialMap.isHFinal_iff_isFinal]
  simpa [e, Edge.mk', stdSimplex.yonedaEquiv_δ_comp] using
    SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (HomotopyCategory.homMk e))


private abbrev ShapeLift := SSet.uliftFunctor.{u+1,u}

private def liftedOppositeJoinedInterval {K D : SSet.{u}}
    (q : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ D) :
    simplicialJoin (Δ[1] : SSet.{u+1}) (ShapeLift.obj K.op) ⟶ ShapeLift.obj D.op :=
  (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u,u+1} ⦋1⦌ K.op).inv ≫
    ShapeLift.map ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋1⦌).inv ≫
      SSet.opFunctor.map q)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedOppositeJoinedInterval_endpoint {K D : SSet.{u}}
    (q : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ D) (i : Fin 2) :
    joinIntervalLimitConeInclusion (ShapeLift.obj K.op) i ≫ liftedOppositeJoinedInterval q =
      (printedYonedaLiftedConeIso K.op).inv ≫
        ShapeLift.map (oppositeCoconeDiagram (joinIntervalConeInclusion K i.rev ≫ q)) := by
  let e := LeanFormalizations.Quasicategories.uliftStdJoinIso.{u,u+1} ⦋1⦌ K.op
  let e₀ := LeanFormalizations.Quasicategories.uliftStdJoinIso.{u,u+1} ⦋0⦌ K.op
  have hn := LeanFormalizations.Quasicategories.uliftStdJoinIso_naturality K.op
    (SimplexCategory.δ i.rev)
  have hLift : joinIntervalLimitConeInclusion (ShapeLift.obj K.op) i ≫ e.inv =
      e₀.inv ≫ ShapeLift.map (joinIntervalLimitConeInclusion K.op i) := by
    apply (cancel_mono e.hom).1
    change (_ ≫ e.inv) ≫ e.hom = (e₀.inv ≫ ShapeLift.map _) ≫ e.hom
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc]
    change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.map (SimplexCategory.δ i.rev) ×ₘ 𝟙 _) =
      e₀.inv ≫ (SSet.uliftFunctor.{u+1,u}.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.map (SimplexCategory.δ i.rev) ×ₘ 𝟙 K.op)) ≫
        (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u,u+1} ⦋1⦌ K.op).hom)
    rw [hn, Iso.inv_hom_id_assoc]
  have hop := LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_inv_naturality K
    (SimplexCategory.δ i.rev)
  rw [SimplexCategory.rev_map_δ] at hop
  unfold liftedOppositeJoinedInterval
  rw [← Category.assoc, hLift, Category.assoc, ← Functor.map_comp]
  congr 1
  apply congrArg ShapeLift.map
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (stdSimplex.map (SimplexCategory.δ i.rev) ×ₘ 𝟙 K.op) ≫
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K ⦋1⦌).inv ≫ SSet.opFunctor.map q) = _
  rw [← Category.assoc, hop, oppositeCoconeDiagram, Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedOppositeJoinedInterval_apex {K D : SSet.{u}}
    (q : LeanFormalizations.Quasicategories.simplicialJoin K (Δ[1] : SSet.{u}) ⟶ D) :
    simplicialJoinInl Δ[1] (ShapeLift.obj K.op) ≫ liftedOppositeJoinedInterval q =
      (LeanFormalizations.Quasicategories.uliftStdIso.{u,u+1} ⦋1⦌).inv ≫
        ShapeLift.map (edgeOp (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[1] ≫ q)) := by
  let e := LeanFormalizations.Quasicategories.uliftStdJoinIso.{u,u+1} ⦋1⦌ K.op
  let a := LeanFormalizations.Quasicategories.uliftStdIso.{u,u+1} ⦋1⦌
  have hl : LeanFormalizations.Quasicategories.simplicialJoinInl Δ[1] (ShapeLift.obj K.op) ≫ e.inv =
      a.inv ≫ ShapeLift.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[1] K.op) := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc]
    change _ = a.inv ≫ (ShapeLift.map (LeanFormalizations.Quasicategories.simplicialJoinInl _ _) ≫
      (LeanFormalizations.Quasicategories.uliftStdJoinIso.{u,u+1} ⦋1⦌ K.op).hom)
    rw [LeanFormalizations.Quasicategories.uliftStdJoinIso_inl, Iso.inv_hom_id_assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ liftedOppositeJoinedInterval q = _
  unfold liftedOppositeJoinedInterval
  rw [← Category.assoc, hl, Category.assoc, ← Functor.map_comp]
  congr 1
  apply congrArg ShapeLift.map
  unfold edgeOp
  rw [← Category.assoc, LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_inv_free,
    Category.assoc, Functor.map_comp]

open RepresentableSubobjects in
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem represented_sieve_isLimit {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (G : (presheaves C) _⦋0⦌) (hG : IsSheaf J G)
    (c : C _⦋0⦌) (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    IsLimitDiagram
      ((printedYonedaLiftedConeIso (((liftSieve.{u,u+1} S).subcomplex : SSet.{u+1}).op)).inv ≫ ShapeLift.map (oppositeCoconeDiagram
        ((simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) (representable.{u,u+1} c)) _
          (sieveDiagram.{u,u+1} c S)).val)) ≫ LocalEquivalences.representedBy (ULift.up G)) := by
  let q := (characteristicCone.{u,u+1} c S).val
  let a := representable.{u,u+1} c
  let Q := liftedOppositeJoinedInterval (sliceConeJoinInterval a q) ≫
    LocalEquivalences.representedBy (ULift.up G)
  have hEnds (i : Fin 2) : joinIntervalLimitConeInclusion _ i ≫ Q =
      (printedYonedaLiftedConeIso (((liftSieve.{u,u+1} S).subcomplex : SSet.{u+1}).op)).inv ≫ ShapeLift.map (oppositeCoconeDiagram
        (joinIntervalConeInclusion _ i.rev ≫ sliceConeJoinInterval a q)) ≫
        LocalEquivalences.representedBy (ULift.up G) := by
    rw [← Category.assoc, liftedOppositeJoinedInterval_endpoint, Category.assoc]
    rfl
  have hEdge : simplicialJoinInl Δ[1] _ ≫ Q = LocalEquivalences.representedEdge (ULift.up G)
      (overVertexEdge a (characteristicApex.{u,u+1} c S)) := by
    rw [← Category.assoc, liftedOppositeJoinedInterval_apex, sliceConeJoinInterval_apex]
    rfl
  have hEq : IsEquivalenceEdge (simplicialJoinInl Δ[1] _ ≫ Q) := by
    rw [hEdge]
    exact hG _ (characteristicArrow_mem_coveringMonomorphisms J c S hS)
  have hLim : IsLimitDiagram (joinIntervalLimitConeInclusion _ 1 ≫ Q) := by
    rw [hEnds, show (1 : Fin 2).rev = 0 from rfl, sliceConeJoinInterval_zero]
    apply LocalEquivalences.representedBy_limit
    apply (isColimitDiagram_iff_isLimitDiagram_opposite _).1
    exact characteristicSourceCone_isColimit c S
  have h := (limitCones_iff_of_joinedApexEquivalence Q hEq).2 hLim
  rw [hEnds, show (0 : Fin 2).rev = 1 from rfl, sliceConeJoinInterval_one] at h
  let D := ((liftSieve.{u,u+1} S).subcomplex : SSet.{u+1})
  have hq : simplicialRightConeDiagram.app D ≫ q = sieveDiagram.{u,u+1} c S :=
    (characteristicCone.{u,u+1} c S).property.1
  exact (congrArg (fun k : D ⟶ Slice a ↦ IsLimitDiagram
    ((printedYonedaLiftedConeIso D.op).inv ≫ ShapeLift.map (oppositeCoconeDiagram
      (simplicialOvercategoryHomEquiv (SSet.const (X := Δ[0]) a) D k).val) ≫
        LocalEquivalences.representedBy (ULift.up G))) hq).mp h

end RepresentedSieve

/-- The comma comparison projects an actual arrow of the cover site to the original slice. -/
def maximalCoverCommaToSlice (y : (covInfinityCat J) _⦋0⦌) :
    maximalCoverComma J y ⟶ RepresentableSubobjects.pointSlice ((covForget J).app (op ⦋0⦌) y) :=
  pullback.fst _ _ ≫ sliceMap (covForget J) (a := y) rfl

/-- The comparison keeps the actual source map of the comma. -/
@[reassoc]
theorem maximalCoverCommaToSlice_projection (y : (covInfinityCat J) _⦋0⦌) :
    maximalCoverCommaToSlice J y ≫
      simplicialOvercategoryProjection (SSet.const (X := Δ[0]) ((covForget J).app (op ⦋0⦌) y)) =
      pullback.snd (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)) (maximalCoverSection J) := by
  rw [maximalCoverCommaToSlice, Category.assoc, sliceMap_projection,
    ← Category.assoc, pullback.condition, Category.assoc, maximalCoverSection_covForget, Category.comp_id]



private abbrev ordinarySieveProperty (y : CovCat (ordinaryJ J)) : ObjectProperty (Over y.obj) :=
  fun x ↦ y.sieve x.hom

private def ordinarySieveToCoverOver (y : CovCat (ordinaryJ J)) :
    (ordinarySieveProperty J y).FullSubcategory ⥤ Over y where
  obj x := Over.mk ((maximalCoverHomEquiv J x.obj.left y).symm ⟨x.obj.hom, x.property⟩)
  map {x z} f := Over.homMk ((maximalCoverFunctor J).map f.hom.left) (by
    apply CovCat.Hom.ext
    exact Over.w f.hom)
  map_id x := by
    apply Over.OverMorphism.ext
    apply CovCat.Hom.ext
    rfl
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply CovCat.Hom.ext
    rfl

private theorem ordinarySieveToCoverOver_source (y : CovCat (ordinaryJ J)) :
    ordinarySieveToCoverOver J y ⋙ Over.forget y =
      (ordinarySieveProperty J y).ι ⋙ Over.forget y.obj ⋙ maximalCoverFunctor J := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinarySieveToCoverOver_toSlice (y : CovCat (ordinaryJ J)) :
    ordinarySieveToCoverOver J y ⋙ Over.post (CovCat.forget (ordinaryJ J)) =
      (ordinarySieveProperty J y).ι := by
  have h (x : (ordinarySieveProperty J y).FullSubcategory) :
      ((ordinarySieveToCoverOver J y ⋙ Over.post (CovCat.forget (ordinaryJ J))).obj x) = x.obj :=
    by cases x with | mk X hX => cases X; rfl
  refine CategoryTheory.Functor.ext h ?_
  intro x z f
  apply Over.OverMorphism.ext
  change f.hom.left = (eqToHom (h x)).left ≫ f.hom.left ≫ (eqToHom (h z).symm).left
  rw [Over.eqToHom_left, Over.eqToHom_left]
  change f.hom.left = eqToHom (rfl : x.obj.left = x.obj.left) ≫ f.hom.left ≫
    eqToHom (rfl : z.obj.left = z.obj.left)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]


private theorem maximalCoverAt_eq (x : CovCat (ordinaryJ J)) (hx : x.sieve = ⊤) :
    (maximalCoverFunctor J).obj x.obj = x := by
  cases x with
  | mk x R hR =>
    change R = ⊤ at hx
    subst R
    rfl

private def ordinarySieveDescent {T : Type u} [SmallCategory T] {y : CovCat (ordinaryJ J)}
    (F : T ⥤ Over y) (h : ∀ t, (F.obj t).left.sieve = ⊤) :
    T ⥤ (ordinarySieveProperty J y).FullSubcategory where
  obj x := ⟨(Over.post (CovCat.forget (ordinaryJ J))).obj (F.obj x), by
    let T := (F.obj x).left
    let f := (F.obj x).hom
    change y.sieve f.hom
    have htop : T.sieve (𝟙 T.obj) := by rw [h x]; trivial
    have hm := f.le_pullback (𝟙 T.obj) htop
    change y.sieve (𝟙 T.obj ≫ f.hom) at hm
    simpa only [Category.id_comp] using hm⟩
  map f := ⟨(Over.post (CovCat.forget (ordinaryJ J))).map (F.map f)⟩
  map_id x := by
    apply (ordinarySieveProperty J y).ι.map_injective
    exact (F ⋙ Over.post (CovCat.forget (ordinaryJ J))).map_id x
  map_comp f g := by
    apply (ordinarySieveProperty J y).ι.map_injective
    exact (F ⋙ Over.post (CovCat.forget (ordinaryJ J))).map_comp f g

private theorem ordinarySieveDescent_toSlice {T : Type u} [SmallCategory T] {y : CovCat (ordinaryJ J)}
    (F : T ⥤ Over y) (h : ∀ t, (F.obj t).left.sieve = ⊤) :
    ordinarySieveDescent J F h ⋙ (ordinarySieveProperty J y).ι =
      F ⋙ Over.post (CovCat.forget (ordinaryJ J)) := rfl


private theorem maximalCoverOver_eq (y : CovCat (ordinaryJ J)) (v : Over y)
    (h : v.left.sieve = ⊤) (hm : y.sieve v.hom.hom) :
    Over.mk ((maximalCoverHomEquiv J v.left.obj y).symm ⟨v.hom.hom, hm⟩) = v := by
  rcases v with ⟨⟨x, S, hS⟩, ⟨⟩, f⟩
  change S = ⊤ at h
  subst S
  change Over.mk _ = Over.mk f
  apply congrArg Over.mk
  apply CovCat.Hom.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem ordinarySieveDescent_toCoverOver {T : Type u} [SmallCategory T]
    {y : CovCat (ordinaryJ J)} (F : T ⥤ Over y) (h : ∀ t, (F.obj t).left.sieve = ⊤) :
    ordinarySieveDescent J F h ⋙ ordinarySieveToCoverOver J y = F := by
  have hObj (t : T) :
      (ordinarySieveDescent J F h ⋙ ordinarySieveToCoverOver J y).obj t = F.obj t :=
    maximalCoverOver_eq J y (F.obj t) (h t) ((ordinarySieveDescent J F h).obj t).property
  refine CategoryTheory.Functor.ext hObj ?_
  intro x z f
  apply Over.OverMorphism.ext
  apply CovCat.Hom.ext
  rw [Over.comp_left, Over.comp_left, Over.eqToHom_left, Over.eqToHom_left]
  change ((F.map f).left).hom = _
  change ((F.map f).left).hom =
    ((CovCat.forget (ordinaryJ J)).map (eqToHom (congrArg (fun U : Over y ↦ U.left) (hObj x)))) ≫
      ((F.map f).left).hom ≫
      ((CovCat.forget (ordinaryJ J)).map (eqToHom (congrArg (fun U : Over y ↦ U.left) (hObj z).symm)))
  rw [eqToHom_map, eqToHom_map]
  change ((F.map f).left).hom =
    eqToHom (rfl : (F.obj x).left.obj = (F.obj x).left.obj) ≫ ((F.map f).left).hom ≫
      eqToHom (rfl : (F.obj z).left.obj = (F.obj z).left.obj)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]


private theorem functor_eq_of_comp_fullInclusion {T B : Type u} [SmallCategory T] [SmallCategory B]
    (P : ObjectProperty B) {F G : T ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) : F = G := by
  let hObj (t : T) : F.obj t = G.obj t := ObjectProperty.FullSubcategory.ext
    (CategoryTheory.Functor.congr_obj h t)
  refine CategoryTheory.Functor.ext hObj ?_
  intro x y f
  apply P.ι.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h f

set_option backward.isDefEq.respectTransparency false in
private theorem ordinarySieve_toCover_isPullback (y : CovCat (ordinaryJ J)) :
    IsPullback
      (show Cat.of (ordinarySieveProperty J y).FullSubcategory ⟶ Cat.of (Over y) from
        Cat.Hom.ofFunctor (ordinarySieveToCoverOver J y))
      (show Cat.of (ordinarySieveProperty J y).FullSubcategory ⟶ Cat.of C.HomotopyCategory from
        Cat.Hom.ofFunctor ((ordinarySieveProperty J y).ι ⋙ Over.forget y.obj))
      (show Cat.of (Over y) ⟶ Cat.of (CovCat (ordinaryJ J)) from Cat.Hom.ofFunctor (Over.forget y))
      (show Cat.of C.HomotopyCategory ⟶ Cat.of (CovCat (ordinaryJ J)) from
        Cat.Hom.ofFunctor (maximalCoverFunctor J)) := by
  apply IsPullback.mk' (Cat.Hom.ext (ordinarySieveToCoverOver_source J y))
  · intro T F G hFG _
    have h₁ := congrArg Cat.Hom.toFunctor hFG
    change F.toFunctor ⋙ ordinarySieveToCoverOver J y = G.toFunctor ⋙ ordinarySieveToCoverOver J y at h₁
    apply Cat.Hom.ext
    apply functor_eq_of_comp_fullInclusion (ordinarySieveProperty J y)
    have hh := congrArg (· ⋙ Over.post (CovCat.forget (ordinaryJ J))) h₁
    change (F.toFunctor ⋙ ordinarySieveToCoverOver J y) ⋙ Over.post (CovCat.forget (ordinaryJ J)) =
      (G.toFunctor ⋙ ordinarySieveToCoverOver J y) ⋙ Over.post (CovCat.forget (ordinaryJ J)) at hh
    rwa [Functor.assoc, Functor.assoc, ordinarySieveToCoverOver_toSlice] at hh
  · intro T F G hFG
    have h₁ := congrArg Cat.Hom.toFunctor hFG
    change F.toFunctor ⋙ Over.forget y = G.toFunctor ⋙ maximalCoverFunctor J at h₁
    have top (t : T) : (F.toFunctor.obj t).left.sieve = ⊤ := by
      have hObj : (F.toFunctor.obj t).left = (maximalCoverFunctor J).obj (G.toFunctor.obj t) :=
        CategoryTheory.Functor.congr_obj h₁ t
      rw [hObj]
      rfl
    let L := ordinarySieveDescent J F.toFunctor top
    refine ⟨Cat.Hom.ofFunctor L, Cat.Hom.ext (ordinarySieveDescent_toCoverOver J F.toFunctor top), ?_⟩
    apply Cat.Hom.ext
    change L ⋙ (ordinarySieveProperty J y).ι ⋙ Over.forget y.obj = G.toFunctor
    let q := CovCat.forget (ordinaryJ J)
    have hPost : Over.post (X := y) q ⋙ Over.forget y.obj = Over.forget y ⋙ q := rfl
    rw [← Functor.assoc, ordinarySieveDescent_toSlice, Functor.assoc]
    change F.toFunctor ⋙ (Over.post (X := y) q ⋙ Over.forget y.obj) = G.toFunctor
    rw [hPost, ← Functor.assoc, h₁, Functor.assoc, maximalCoverFunctor_forget]
    exact Functor.comp_id G.toFunctor

private theorem ordinarySieve_nerve_isPullback (y : CovCat (ordinaryJ J)) :
    IsPullback (nerveMap (ordinarySieveToCoverOver J y))
      (nerveMap ((ordinarySieveProperty J y).ι ⋙ Over.forget y.obj))
      (nerveMap (Over.forget y)) (nerveMap (maximalCoverFunctor J)) := by
  let := nerveAdjunction.rightAdjoint_preservesLimits
  exact (ordinarySieve_toCover_isPullback J y).map nerveFunctor


private abbrev coverNerveProjection : covInfinityCat J ⟶ nerve (CovCat (ordinaryJ J)) :=
  pullback.snd (nerveAdjunction.unit.app C) (nerveMap (CovCat.forget (ordinaryJ J)))

private abbrev baseCoverVertex (y : (covInfinityCat J) _⦋0⦌) : (nerve C.HomotopyCategory) _⦋0⦌ :=
  (nerveAdjunction.unit.app C).app (op ⦋0⦌) ((covForget J).app (op ⦋0⦌) y)

private theorem coverNerveVertex_forget (y : (covInfinityCat J) _⦋0⦌) :
    (nerveMap (CovCat.forget (ordinaryJ J))).app (op ⦋0⦌) ((coverNerveProjection J).app (op ⦋0⦌) y) =
      baseCoverVertex J y :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := nerveAdjunction.unit.app C)
      (g := nerveMap (CovCat.forget (ordinaryJ J)))) (op ⦋0⦌)) y).symm

private theorem coverSlice_isPullback (y : (covInfinityCat J) _⦋0⦌) :
    IsPullback (sliceMap (covForget J) (a := y) rfl) (sliceMap (coverNerveProjection J) (a := y) rfl)
      (sliceMap (nerveAdjunction.unit.app C) (a := (covForget J).app (op ⦋0⦌) y) rfl)
      (sliceMap (nerveMap (CovCat.forget (ordinaryJ J))) (coverNerveVertex_forget J y)) :=
  slice_isPullback (IsPullback.of_hasPullback _ _) y _ _ _ rfl rfl rfl (coverNerveVertex_forget J y)

private abbrev ordinaryCoverComma (y : (covInfinityCat J) _⦋0⦌) :=
  pullback
    (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) ((coverNerveProjection J).app (op ⦋0⦌) y)))
    (nerveMap (maximalCoverFunctor J))


set_option backward.isDefEq.respectTransparency false in
private theorem ordinarySieve_toComma_isPullback (y : (covInfinityCat J) _⦋0⦌) :
    IsPullback
      (nerveMap (ordinarySieveToCoverOver J (chosenCover J y)) ≫
        (nerveSliceIso ((coverNerveProjection J).app (op ⦋0⦌) y)).inv)
      (nerveMap ((ordinarySieveProperty J (chosenCover J y)).ι ⋙ Over.forget (chosenCover J y).obj))
      (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) ((coverNerveProjection J).app (op ⦋0⦌) y)))
      (nerveMap (maximalCoverFunctor J)) := by
  let a := (coverNerveProjection J).app (op ⦋0⦌) y
  let e := nerveSliceIso a
  let p := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) a)
  let n := nerveMap (Over.forget (chosenCover J y))
  have hp : e.hom ≫ n = p := nerveSliceIso_overForget a
  have hp' : e.inv ≫ p = n := by rw [← hp, Iso.inv_hom_id_assoc]
  have he : IsPullback e.inv n p (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [hp', Category.comp_id]⟩
  have h := (ordinarySieve_nerve_isPullback J (chosenCover J y)).paste_horiz he
  rw [Category.comp_id] at h
  exact h

/-- The ordinary maximal-cover comma is the actual nerve of the selected sieve. -/
private def ordinarySieveCommaIso (y : (covInfinityCat J) _⦋0⦌) :
    nerve (ordinarySieveProperty J (chosenCover J y)).FullSubcategory ≅ ordinaryCoverComma J y :=
  (ordinarySieve_toComma_isPullback J y).isoPullback

private theorem ordinarySieveCommaIso_source (y : (covInfinityCat J) _⦋0⦌) :
    (ordinarySieveCommaIso J y).hom ≫ pullback.snd _ _ =
      nerveMap ((ordinarySieveProperty J (chosenCover J y)).ι ⋙ Over.forget (chosenCover J y).obj) :=
  (ordinarySieve_toComma_isPullback J y).isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private def maximalCoverCommaToOrdinary (y : (covInfinityCat J) _⦋0⦌) :
    maximalCoverComma J y ⟶ ordinaryCoverComma J y :=
  pullback.lift (pullback.fst _ _ ≫ sliceMap (coverNerveProjection J) (a := y) rfl)
    (pullback.snd _ _ ≫ nerveAdjunction.unit.app C) (by
      rw [Category.assoc, sliceMap_projection, ← Category.assoc, pullback.condition,
        Category.assoc, maximalCoverSection_snd, Category.assoc])

private def ordinaryCoverCommaToBase (y : (covInfinityCat J) _⦋0⦌) :
    ordinaryCoverComma J y ⟶ Slice (baseCoverVertex J y) :=
  pullback.fst _ _ ≫
    sliceMap (nerveMap (CovCat.forget (ordinaryJ J))) (coverNerveVertex_forget J y)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryCoverCommaToBase_projection (y : (covInfinityCat J) _⦋0⦌) :
    ordinaryCoverCommaToBase J y ≫ simplicialOvercategoryProjection (SSet.const (X := Δ[0]) (baseCoverVertex J y)) =
      pullback.snd _ _ := by
  rw [ordinaryCoverCommaToBase, Category.assoc, sliceMap_projection, ← Category.assoc,
    pullback.condition, Category.assoc]
  have h : nerveMap (maximalCoverFunctor J) ≫ nerveMap (CovCat.forget (ordinaryJ J)) =
      𝟙 (nerve C.HomotopyCategory) := by
    let A := Cat.of C.HomotopyCategory
    let B := Cat.of (CovCat (ordinaryJ J))
    let f : A ⟶ B := Cat.Hom.ofFunctor (maximalCoverFunctor J)
    let g : B ⟶ A := Cat.Hom.ofFunctor (CovCat.forget (ordinaryJ J))
    change nerveFunctor.map f ≫ nerveFunctor.map g = 𝟙 (nerveFunctor.obj A)
    rw [← nerveFunctor.map_comp]
    have hcomp : f ≫ g = 𝟙 A := rfl
    rw [hcomp, nerveFunctor.map_id]
  rw [h, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverComma_isPullback (y : (covInfinityCat J) _⦋0⦌) :
    IsPullback (maximalCoverCommaToSlice J y) (maximalCoverCommaToOrdinary J y)
      (sliceMap (nerveAdjunction.unit.app C) (a := (covForget J).app (op ⦋0⦌) y) rfl)
      (ordinaryCoverCommaToBase J y) := by
  let cy := (covForget J).app (op ⦋0⦌) y
  let ny := (coverNerveProjection J).app (op ⦋0⦌) y
  let dy := baseCoverVertex J y
  let pl := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) y)
  let pc := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) cy)
  let pn := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) ny)
  let pd := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) dy)
  let i := sliceMap (covForget J) (a := y) rfl
  let j := sliceMap (coverNerveProjection J) (a := y) rfl
  let f := sliceMap (nerveAdjunction.unit.app C) (a := cy) rfl
  let g := sliceMap (nerveMap (CovCat.forget (ordinaryJ J))) (coverNerveVertex_forget J y)
  let α := maximalCoverCommaToSlice J y
  let β := maximalCoverCommaToOrdinary J y
  let γ := ordinaryCoverCommaToBase J y
  have hα : α = pullback.fst pl (maximalCoverSection J) ≫ i := rfl
  have hβ₀ : β ≫ pullback.fst pn (nerveMap (maximalCoverFunctor J)) =
      pullback.fst pl (maximalCoverSection J) ≫ j := pullback.lift_fst _ _ _
  have hβ₁ : β ≫ pullback.snd pn (nerveMap (maximalCoverFunctor J)) =
      pullback.snd pl (maximalCoverSection J) ≫ nerveAdjunction.unit.app C := pullback.lift_snd _ _ _
  have hγ : γ = pullback.fst pn (nerveMap (maximalCoverFunctor J)) ≫ g := rfl
  have hγp : γ ≫ pd = pullback.snd pn (nerveMap (maximalCoverFunctor J)) :=
    ordinaryCoverCommaToBase_projection J y
  let h := coverSlice_isPullback J y
  have w : α ≫ f = β ≫ γ := by
    rw [hα, Category.assoc, h.w, ← Category.assoc, ← hβ₀, Category.assoc, ← hγ]
  refine IsPullback.mk' w (fun T F G hF hG ↦ ?_) (fun T F G hFG ↦ ?_)
  · apply pullback.hom_ext
    · apply h.hom_ext
      · change F ≫ α = G ≫ α at hF
        rw [hα, ← Category.assoc, ← Category.assoc] at hF
        exact hF
      · have hh := congrArg (· ≫ pullback.fst pn (nerveMap (maximalCoverFunctor J))) hG
        rw [Category.assoc, Category.assoc, hβ₀, ← Category.assoc, ← Category.assoc] at hh
        exact hh
    · have hαp : α ≫ pc = pullback.snd pl (maximalCoverSection J) :=
        maximalCoverCommaToSlice_projection J y
      have hh := congrArg (· ≫ pc) hF
      rw [Category.assoc, Category.assoc, hαp] at hh
      exact hh
  · change F ≫ f = G ≫ γ at hFG
    have hFG' : F ≫ f = (G ≫ pullback.fst pn (nerveMap (maximalCoverFunctor J))) ≫ g := by
      rw [Category.assoc, ← hγ]
      exact hFG
    let u := h.lift F (G ≫ pullback.fst pn (nerveMap (maximalCoverFunctor J))) hFG'
    have huF : u ≫ i = F := IsPullback.lift_fst _ _ _ _
    have huG : u ≫ j = G ≫ pullback.fst pn (nerveMap (maximalCoverFunctor J)) :=
      IsPullback.lift_snd _ _ _ _
    let v := F ≫ pc
    let η : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
    have hfp : f ≫ pd = pc ≫ η := sliceMap_projection η rfl
    have hBase : G ≫ pullback.snd pn (nerveMap (maximalCoverFunctor J)) = v ≫ η := by
      rw [← hγp, ← Category.assoc, ← hFG, Category.assoc, hfp, ← Category.assoc]
    have hv : u ≫ pl = v ≫ maximalCoverSection J := by
      apply pullback.hom_ext
      · change (u ≫ pl) ≫ covForget J = (v ≫ maximalCoverSection J) ≫ covForget J
        rw [Category.assoc, ← sliceMap_projection (covForget J) (a := y) rfl,
          ← Category.assoc, huF, Category.assoc, maximalCoverSection_covForget, Category.comp_id]
      · change (u ≫ pl) ≫ coverNerveProjection J = (v ≫ maximalCoverSection J) ≫ coverNerveProjection J
        rw [Category.assoc, ← sliceMap_projection (coverNerveProjection J) (a := y) rfl,
          ← Category.assoc, huG, Category.assoc, pullback.condition, ← Category.assoc, Category.assoc v]
        have hS : maximalCoverSection J ≫ coverNerveProjection J =
            η ≫ nerveMap (maximalCoverFunctor J) := maximalCoverSection_snd J
        rw [hS, ← Category.assoc v]
        exact congrArg (· ≫ nerveMap (maximalCoverFunctor J)) hBase
    let z := pullback.lift u v hv
    refine ⟨z, ?_, ?_⟩
    · change z ≫ α = F
      rw [hα, ← Category.assoc, pullback.lift_fst, huF]
    · apply pullback.hom_ext
      · rw [Category.assoc, hβ₀, ← Category.assoc, pullback.lift_fst, huG]
      · rw [Category.assoc, hβ₁, ← Category.assoc, pullback.lift_snd]
        exact hBase.symm


private def nerveOverTransport {T : Type u} [SmallCategory T] {a b : T} (h : a = b) :
    nerve (Over a) ≅ nerve (Over b) := eqToIso (congrArg (fun c ↦ nerve (Over c)) h)

private theorem nerveOverTransport_arrow {T : Type u} [SmallCategory T] {a b : T} (h : a = b)
    (v : (nerve (Over a)) _⦋0⦌) :
    Arrow.mk (nerveEquiv ((nerveOverTransport h).hom.app (op ⦋0⦌) v)).hom =
      Arrow.mk (nerveEquiv v).hom := by
  subst b
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nerveSliceIso_natural_of_eq {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (a : (nerve A) _⦋0⦌) {b : (nerve B) _⦋0⦌} (h : (nerveMap F).app (op ⦋0⦌) a = b) :
    sliceMap (nerveMap F) h ≫ (nerveSliceIso b).hom ≫ (nerveOverTransport
      (show nerveEquiv b = F.obj (nerveEquiv a) from congrArg nerveEquiv h.symm)).hom =
      (nerveSliceIso a).hom ≫ nerveMap (Over.post (X := nerveEquiv a) F) := by
  subst b
  have hId : (nerveOverTransport (show nerveEquiv ((nerveMap F).app (op ⦋0⦌) a) =
      F.obj (nerveEquiv a) from rfl)).hom = 𝟙 (nerve (Over (F.obj (nerveEquiv a)))) := rfl
  rw [hId]
  let j := sliceMap (nerveMap F) (a := a) rfl
  let k := (nerveSliceIso ((nerveMap F).app (op ⦋0⦌) a)).hom
  have hk : k ≫ 𝟙 (nerve (Over (F.obj (nerveEquiv a)))) = k := Category.comp_id k
  exact (congrArg (j ≫ ·) hk).trans (nerveSliceIso_natural F a)

private def coverBaseNerveIso (y : (covInfinityCat J) _⦋0⦌) :
    Slice (baseCoverVertex J y) ≅ nerve (Over (chosenCover J y).obj) :=
  nerveSliceIso (baseCoverVertex J y) ≪≫ nerveOverTransport (show
    nerveEquiv (baseCoverVertex J y) = (chosenCover J y).obj from
      congrArg nerveEquiv (coverNerveVertex_forget J y).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryCoverCommaToBase_comparison (y : (covInfinityCat J) _⦋0⦌) :
    (ordinarySieveCommaIso J y).hom ≫ ordinaryCoverCommaToBase J y ≫ (coverBaseNerveIso J y).hom =
      nerveMap (ordinarySieveProperty J (chosenCover J y)).ι := by
  let a := (coverNerveProjection J).app (op ⦋0⦌) y
  let f := CovCat.forget (ordinaryJ J)
  let e := ordinarySieveCommaIso J y
  let i := nerveMap (ordinarySieveToCoverOver J (chosenCover J y))
  let p := simplicialOvercategoryProjection (SSet.const (X := Δ[0]) a)
  let s := nerveMap (maximalCoverFunctor J)
  have hh : e.hom ≫ pullback.fst p s = i ≫ (nerveSliceIso a).inv :=
    (ordinarySieve_toComma_isPullback J y).isoPullback_hom_fst
  have hNat : sliceMap (nerveMap f) (coverNerveVertex_forget J y) ≫ (coverBaseNerveIso J y).hom =
      (nerveSliceIso a).hom ≫ nerveMap (Over.post (X := chosenCover J y) f) :=
    nerveSliceIso_natural_of_eq f a (coverNerveVertex_forget J y)
  rw [ordinaryCoverCommaToBase, Category.assoc, hNat, ← Category.assoc, hh, Category.assoc,
    Iso.inv_hom_id_assoc, ← nerveMap_composition, ordinarySieveToCoverOver_toSlice]

private def coverSliceNerveComparison (y : (covInfinityCat J) _⦋0⦌) :
    Slice ((covForget J).app (op ⦋0⦌) y) ⟶ nerve (Over (chosenCover J y).obj) :=
  sliceMap (nerveAdjunction.unit.app C) (a := (covForget J).app (op ⦋0⦌) y) rfl ≫
    (coverBaseNerveIso J y).hom

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverComma_nervePullback (y : (covInfinityCat J) _⦋0⦌) :
    IsPullback (maximalCoverCommaToSlice J y)
      (maximalCoverCommaToOrdinary J y ≫ (ordinarySieveCommaIso J y).inv)
      (coverSliceNerveComparison J y)
      (nerveMap (ordinarySieveProperty J (chosenCover J y)).ι) := by
  apply (maximalCoverComma_isPullback J y).of_iso (Iso.refl _) (Iso.refl _)
    (ordinarySieveCommaIso J y).symm (coverBaseNerveIso J y)
  · simp
  · simp
  · simp [coverSliceNerveComparison]
  · have h := ordinaryCoverCommaToBase_comparison J y
    rw [← h, Iso.symm_hom, Iso.inv_hom_id_assoc]

private theorem sieve_mem_of_arrow_eq {T : Type u} [SmallCategory T] {x x' a b : T}
    {f : x ⟶ a} {g : x' ⟶ b} (eq : Arrow.mk f = Arrow.mk g) (h : a = b) (S : Sieve b) :
    S (f ≫ eqToHom h) ↔ S g := by
  have hx : x = x' := congrArg Arrow.left eq
  subst x'
  subst b
  rw [(Arrow.mk_inj _ _).mp eq, eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem coverSliceNerveComparison_arrow (y : (covInfinityCat J) _⦋0⦌)
    (x : Slice ((covForget J).app (op ⦋0⦌) y) _⦋0⦌) :
    Arrow.mk (nerveEquiv ((coverSliceNerveComparison J y).app (op ⦋0⦌) x)).hom =
      Arrow.mk (HomotopyCategory.homMk (overVertexEdgeStruct ((covForget J).app (op ⦋0⦌) y) x)) := by
  let b := baseCoverVertex J y
  let c := (covForget J).app (op ⦋0⦌) y
  let n : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
  let j := sliceMap n (a := c) (b := b) rfl
  let hx : nerveEquiv b = (chosenCover J y).obj := congrArg nerveEquiv (coverNerveVertex_forget J y).symm
  change Arrow.mk (nerveEquiv ((nerveOverTransport hx).hom.app (op ⦋0⦌)
      ((nerveSliceIso b).hom.app (op ⦋0⦌) (j.app (op ⦋0⦌) x)))).hom = _
  rw [nerveOverTransport_arrow, nerveSliceIso_object_arrow, overVertexEdge_sliceMap,
    SSet.yonedaEquiv_comp]
  have he : n.app (op ⦋1⦌) (SSet.yonedaEquiv (overVertexEdge c x)) = ComposableArrows.mk₁
      (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge c x)))) :=
    nerveAdjunction_unit_edge _
  rw [he]
  exact Truncated.HomotopyCategory.congr_arrowMk_homMk _ _ rfl

private theorem maximalCoverComma_nerveSelected (y : (covInfinityCat J) _⦋0⦌) :
    nerveFullSelected (coverSliceNerveComparison J y) (ordinarySieveProperty J (chosenCover J y)) =
      (originalCover J y).obj := by
  funext v
  apply propext
  induction v using HomotopyCategory.rec with
  | mk x =>
    rw [originalCover, sieveEquivObjectSieve_apply_obj, overHomotopyFunctor_obj_mk]
    change (chosenCover J y).sieve (nerveEquiv ((coverSliceNerveComparison J y).app (op ⦋0⦌) x)).hom ↔
      (chosenCover J y).sieve (HomotopyCategory.homMk (overVertexEdgeStruct _ x) ≫
        eqToHom (chosenCover_obj J y).symm)
    exact (sieve_mem_of_arrow_eq (coverSliceNerveComparison_arrow J y x).symm
      (chosenCover_obj J y).symm (chosenCover J y).sieve).symm

/-- The actual comma of the maximal-sieve section is the full subcategory of
the original slice on the arrows of the chosen sieve. -/
def maximalCoverCommaIsoOriginalSieve (y : (covInfinityCat J) _⦋0⦌) :
    maximalCoverComma J y ≅ ((originalCover J y).subcomplex : SSet.{u}) :=
  let p := maximalCoverComma_nervePullback J y
  let q := nerveFullPullback_isPullback (coverSliceNerveComparison J y)
    (ordinarySieveProperty J (chosenCover J y))
  (p.isoPullback ≪≫ q.isoPullback.symm) ≪≫
    eqToIso (congrArg (fun P ↦ (fullSubcategory _ P : SSet.{u})) (maximalCoverComma_nerveSelected J y))

set_option backward.isDefEq.respectTransparency false in
/-- The original sieve comparison is over the actual original slice. -/
@[reassoc]
theorem maximalCoverCommaIsoOriginalSieve_ι (y : (covInfinityCat J) _⦋0⦌) :
    (maximalCoverCommaIsoOriginalSieve J y).hom ≫ (originalCover J y).subcomplex.ι =
      maximalCoverCommaToSlice J y := by
  let p := maximalCoverComma_nervePullback J y
  let q := nerveFullPullback_isPullback (coverSliceNerveComparison J y)
    (ordinarySieveProperty J (chosenCover J y))
  have hCast :
      (eqToIso (congrArg (fun P ↦ (fullSubcategory _ P : SSet.{u}))
        (maximalCoverComma_nerveSelected J y))).hom ≫ (originalCover J y).subcomplex.ι =
          (fullSubcategory _ (nerveFullSelected (coverSliceNerveComparison J y)
            (ordinarySieveProperty J (chosenCover J y)))).ι := by
    have aux {K : SSet.{u}} {P P' : ObjectProperty K.HomotopyCategory} (h : P = P') :
        (eqToIso (congrArg (fun P₀ ↦ (fullSubcategory K P₀ : SSet.{u})) h)).hom ≫
          (fullSubcategory K P').ι = (fullSubcategory K P).ι := by
      subst P'
      simp
    exact aux (maximalCoverComma_nerveSelected J y)
  rw [maximalCoverCommaIsoOriginalSieve, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Category.assoc, hCast]
  have hq : q.isoPullback.inv ≫
        (fullSubcategory _ (nerveFullSelected (coverSliceNerveComparison J y)
          (ordinarySieveProperty J (chosenCover J y)))).ι =
      pullback.fst (coverSliceNerveComparison J y) (nerveMap (ordinarySieveProperty J (chosenCover J y)).ι) :=
    (Iso.inv_comp_eq q.isoPullback).2 q.isoPullback_hom_fst.symm
  exact (congrArg (p.isoPullback.hom ≫ ·) hq).trans p.isoPullback_hom_fst

/-- Restrict the pointwise right extension of the source presheaf to maximal covers. -/
abbrev maximalCoverPresheaf : presheaves C ⟶ presheaves C :=
  sourceRestriction J ≫ projectionRightExtension J ≫ restrict (maximalCoverSection J)

private def projectionAdjunctionCounit :
    SSet.Homotopy (projectionRightExtension J ≫ projectionRestriction J)
      (𝟙 (presheaves (plusSite J))) := by
  let P := presheaves (plusSite J)
  let R := projectionRightExtension J
  let L := projectionRestriction J
  let : P.op.Quasicategory := quasicategory_op
  let : (presheaves (covInfinityCat J)).op.Quasicategory := quasicategory_op
  let e : P.op.op ≅ P := opFunctorCompOpFunctorIso.app P
  let hAdj := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (opFunctor.map R) (opFunctor.map L)).1 (projectionRightExtension_isRightAdjoint J).op
  let η := Classical.choose hAdj
  let h := homotopyUnderOpposite η
  have h₀ : e.inv ≫ opFunctor.map (opFunctor.map R ≫ opFunctor.map L) ≫ e.hom = R ≫ L := by
    have hNat : e.inv ≫ opFunctor.map (opFunctor.map (R ≫ L)) = (R ≫ L) ≫ e.inv :=
      (opFunctorCompOpFunctorIso.inv.naturality (R ≫ L)).symm
    rw [← Functor.map_comp, ← Category.assoc, hNat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h₁ : e.inv ≫ opFunctor.map (𝟙 P.op) ≫ e.hom = 𝟙 P := by
    have hId : opFunctor.map (𝟙 P.op) = 𝟙 P.op.op := opFunctor.map_id P.op
    rw [hId, Category.id_comp, Iso.inv_hom_id]
  exact h₀ ▸ h₁ ▸ whiskerHomotopy e.inv e.hom h

/-- The canonical comparison with evaluation at the identity-arrow section. -/
def maximalCoverComparison : SSet.Homotopy (maximalCoverPresheaf J) (𝟙 (presheaves C)) := by
  let h := whiskerHomotopy (sourceRestriction J) (restrict (identityArrowSection J))
    (projectionAdjunctionCounit J)
  have h₀ : sourceRestriction J ≫ (projectionRightExtension J ≫ projectionRestriction J) ≫
      restrict (identityArrowSection J) = maximalCoverPresheaf J := by
    rw [Category.assoc, projectionRestriction_identityArrowSection]
  have h₁ : sourceRestriction J ≫ 𝟙 (presheaves (plusSite J)) ≫
      restrict (identityArrowSection J) = 𝟙 (presheaves C) := by
    rw [Category.id_comp, sourceRestriction_identityArrowSection]
  exact h₀ ▸ h₁ ▸ h

/-- The last arrow of the printed unit, as the mate of restriction along the
maximal-cover section. It retains the exact reviewed `ρ!` adjunction. -/
def maximalCoverToPlus : SSet.Homotopy (maximalCoverPresheaf J) (plus J) := by
  let A := sourceRestriction J ≫ projectionRightExtension J
  let s := restrict (maximalCoverSection J)
  let η := (forgetAdjunctionUnit J).val
  refine homotopyOfCylinder (A ▷ Δ[1] ≫ η.h ≫ s) ?_ ?_
  · rw [ι₀_comp_assoc, η.h₀_assoc, Category.id_comp, Category.assoc]
  · rw [ι₁_comp_assoc, η.h₁_assoc, Category.assoc, Category.assoc,
      forgetRestriction_maximalCoverSection, Category.comp_id]
    rfl

end
end HigherToposTheory.CoveringSievePlus
