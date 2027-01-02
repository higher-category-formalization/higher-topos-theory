module

public import HigherToposTheory.Chapter4.RelativeFatJoin
public import HigherToposTheory.Chapter3.CartesianExponentials
import LeanFormalizations.Quasicategories.FinalObjects
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Cartesian fibrations of parametrized overcategories

HTT Lemma 5.2.5.4 (April 9, 2017, printed pp. 356–357,
[PDF pp. 374–375](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=374)).
We use the relative fat join of HTT Definition 4.2.2.1. For a product diagram over
`S`, its cylinder against a probe `Z → S` has parameter `K × Z` and lies over
`Z → S`. The two endpoint conditions and the requirement on the whole path
over `S` are imposed separately in the representing pullback. After lifting the
free vertex, the marked pushout-product lifting property extends the path
with both endpoints prescribed. Its image in `Y` prescribes the whole path
over `S`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace ParametrizedFatOvercategory

open MarkedSSet (flat flatExp flatExpMap)

/-! ### Boundary restriction in marked exponentials -/

private abbrev I : SSet.{u} := Δ[1]
private abbrev B : SSet.{u} := (∂Δ[1] : SSet.{u})
private abbrev j : B.{u} ⟶ I.{u} := (∂Δ[1]).ι
private abbrev b₀ : (Δ[0] : SSet.{u}) ⟶ B.{u} := SSet.boundary.ι (1 : Fin 2)
private abbrev b₁ : (Δ[0] : SSet.{u}) ⟶ B.{u} := SSet.boundary.ι (0 : Fin 2)
private abbrev v₀ : B.{u} _⦋0⦌ := SSet.yonedaEquiv b₀
private abbrev v₁ : B.{u} _⦋0⦌ := SSet.yonedaEquiv b₁

private theorem boundary_vertex_cases (v : B.{u} _⦋0⦌) : v = v₀ ∨ v = v₁ := by
  have hs : v.val 0 = 0 ∨ v.val 0 = 1 := by
    generalize v.val 0 = k
    fin_cases k <;> simp
  rcases hs with hs | hs
  · left
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    exact hs
  · right
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    exact hs

private theorem boundary_hom_ext {W : SSet.{u}} {f g : B.{u} ⟶ W}
    (h₀ : b₀ ≫ f = b₀ ≫ g) (h₁ : b₁ ≫ f = b₁ ≫ g) : f = g := by
  apply SSet.boundary.hom_ext
  intro i
  fin_cases i
  · exact h₁
  · exact h₀

private theorem pre_eval {A A' T : SSet.{u}} (i : A ⟶ A') (k : A _⦋0⦌) :
    (pre i).app T ≫ evalAtVertex k T = evalAtVertex (i.app _ k) T := by
  have he : lift (SSet.const k) (𝟙 ((ihom A').obj T)) ≫ (i ▷ _) =
      lift (SSet.const (i.app _ k)) (𝟙 ((ihom A').obj T)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, he]
  simpa only [Category.id_comp, uncurry_id_eq_ev] using
    (comp_evalAtVertex (i.app _ k) (𝟙 ((ihom A').obj T))).symm

private def flatExpPre {A A' : SSet.{u}} (i : A ⟶ A') (T : MarkedSSet.{u}) :
    flatExp A' T ⟶ flatExp A T where
  hom := (pre i).app T.obj
  map_mem {e} h k := by
    rw [Category.assoc, pre_eval]
    exact h (i.app _ k)

private theorem flatExpPre_natural {A A' : SSet.{u}} (i : A ⟶ A')
    {T T' : MarkedSSet.{u}} (p : T ⟶ T') :
    flatExpMap A' p ≫ flatExpPre i T' = flatExpPre i T ≫ flatExpMap A p :=
  MarkedSSet.hom_ext ((pre i).naturality p.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem ihomFlatIso_pre {A A' : SSet.{u}} (i : A ⟶ A')
    (T : MarkedSSet.{u}) :
    (pre (flat.map i)).app T ≫ (MarkedSSet.ihomFlatIso A T).hom =
      (MarkedSSet.ihomFlatIso A' T).hom ≫ flatExpPre i T := by
  apply MarkedSSet.hom_ext
  change (MarkedSSet.curryHom (flat.map i ▷ _ ≫
    MarkedSSet.uncurryHom (𝟙 _))).hom ≫ (MarkedSSet.ihomSubcomplex (flat.obj A) T).ι =
      (MarkedSSet.ihomSubcomplex (flat.obj A') T).ι ≫ (pre i).app T.obj
  rw [MarkedSSet.curryHom_hom_ι]
  change curry ((flat.map i ▷ _).hom ≫
    MarkedSSet.tensorHomUnderlying (MarkedSSet.uncurryHom (𝟙 _))) = _
  rw [MarkedSSet.whiskerRight_hom, MarkedSSet.tensorHomUnderlying_uncurryHom]
  simp only [MarkedSSet.id_hom, Category.id_comp]
  rw [← uncurry_pre_app, curry_uncurry]

private abbrev relativeRestrictionTarget {A A' : SSet.{u}} (i : A ⟶ A')
    {X Y : MarkedSSet.{u}} (q : X ⟶ Y) :=
  pullback (flatExpMap A q) (flatExpPre i Y)

private def relativeRestriction {A A' : SSet.{u}} (i : A ⟶ A')
    {X Y : MarkedSSet.{u}} (q : X ⟶ Y) : flatExp A' X ⟶ relativeRestrictionTarget i q :=
  pullback.lift (flatExpPre i X) (flatExpMap A' q) (flatExpPre_natural i q).symm

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rlp_relativeRestriction {A A' : SSet.{u}} (i : A ⟶ A') [Mono i]
    {X Y : MarkedSSet.{u}} (q : X ⟶ Y) (hq : MarkedSSet.markedAnodyne.rlp q) :
    MarkedSSet.markedAnodyne.rlp (relativeRestriction i q) := by
  let q₀ := (ihom (flat.obj A)).map q
  let r₁ := (pre (flat.map i)).app Y
  let r₀ := (pre (flat.map i)).app X
  let q₁ := (ihom (flat.obj A')).map q
  let e₀ := MarkedSSet.ihomFlatIso A X
  let e₁ := MarkedSSet.ihomFlatIso A Y
  let e₂ := MarkedSSet.ihomFlatIso A' Y
  let em := MarkedSSet.ihomFlatIso A' X
  have hq₀ : e₀.hom ≫ flatExpMap A q = q₀ ≫ e₁.hom :=
    (MarkedSSet.ihomFlatArrowIso A q).hom.w
  have hr₁ : e₂.hom ≫ flatExpPre i Y = r₁ ≫ e₁.hom := (ihomFlatIso_pre i Y).symm
  have hPull : IsPullback (pullback.fst q₀ r₁ ≫ e₀.hom)
      (pullback.snd q₀ r₁ ≫ e₂.hom) (flatExpMap A q) (flatExpPre i Y) :=
    (IsPullback.of_hasPullback q₀ r₁).of_iso (Iso.refl _) e₀ e₂ e₁
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp]) hq₀.symm hr₁.symm
  let e : pullback q₀ r₁ ≅ relativeRestrictionTarget i q := hPull.isoPullback
  let ordinary := (Opposite.op (Arrow.mk (flat.map i)) ⋔ Arrow.mk q)
  have ho : ordinary.hom = pullback.lift (f := q₀) (g := r₁) r₀ q₁
      ((pre (flat.map i)).naturality q).symm := rfl
  let ir : ordinary ≅ Arrow.mk (relativeRestriction i q) :=
    Arrow.isoMk em e (by
      change em.hom ≫ relativeRestriction i q = ordinary.hom ≫ e.hom
      rw [ho]
      apply pullback.hom_ext
      · simp only [Category.assoc, relativeRestriction, e, hPull.isoPullback_hom_fst,
          pullback.lift_fst, pullback.lift_fst_assoc]
        exact (ihomFlatIso_pre i X).symm
      · simp only [Category.assoc, relativeRestriction, e, hPull.isoPullback_hom_snd,
          pullback.lift_snd, pullback.lift_snd_assoc]
        exact (MarkedSSet.ihomFlatArrowIso A' q).hom.w)
  apply (MarkedSSet.markedAnodyne.rlp.arrow_mk_iso_iff ir).1
  intro C D f hf
  have hi : MarkedSSet.cofibrations (flat.map i) := (MarkedSSet.cofibrations_iff _).2 inferInstance
  exact MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff'.1
    (hq _ (MarkedSSet.markedAnodyne_pushoutProduct hf hi))

/-! ### The pullback model -/

private def swapCurry {A T U : SSet.{u}} (f : T ⟶ (ihom A).obj U) :
    A ⟶ (ihom T).obj U :=
  curry ((β_ T A).hom ≫ uncurry f)

private theorem swapCurry_injective {A T U : SSet.{u}} :
    Function.Injective (swapCurry (A := A) (T := T) (U := U)) := by
  intro f g h
  exact uncurry_injective ((cancel_epi (β_ T A).hom).1 (curry_injective h))

private theorem face_swapCurry {A T U : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ A)
    (f : T ⟶ (ihom A).obj U) :
    b ≫ swapCurry f = curry (fst T (Δ[0] : SSet.{u}) ≫
      f ≫ evalAtVertex (yonedaEquiv b) U) := by
  rw [swapCurry, ← curry_natural_left, comp_evalAtVertex]
  apply congrArg curry
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, braiding_hom_fst, lift_fst]
    have hb : SSet.const (yonedaEquiv b) = b := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    exact (congrArg (fun x : Δ[0] ⟶ A ↦ snd T (Δ[0] : SSet.{u}) ≫ x) hb.symm).trans
      (SSet.comp_const _ _)
  · simp

private def boundaryPair {T U : SSet.{u}} (a b : T ⟶ U) :
    T ⟶ (ihom B).obj U :=
  let faces := LeanFormalizations.Quasicategories.boundaryOneOfVertices
    (yonedaEquiv (curry (fst T (Δ[0] : SSet.{u}) ≫ a)))
    (yonedaEquiv (curry (fst T (Δ[0] : SSet.{u}) ≫ b)))
  swapCurry faces

private theorem swapCurry_swapCurry {A T U : SSet.{u}} (f : T ⟶ (ihom A).obj U) :
    swapCurry (swapCurry f) = f := by
  rw [swapCurry, swapCurry, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]

private theorem eval_boundaryPair {T U : SSet.{u}} (a b : T ⟶ U) (i : Fin 2) :
    boundaryPair a b ≫ evalAtVertex (yonedaEquiv (SSet.boundary.ι i)) U =
      if i = 0 then b else a := by
  have h := face_swapCurry (SSet.boundary.ι i) (boundaryPair a b)
  have hfaces : swapCurry (boundaryPair a b) =
      LeanFormalizations.Quasicategories.boundaryOneOfVertices
        (yonedaEquiv (curry (fst T (Δ[0] : SSet.{u}) ≫ a)))
        (yonedaEquiv (curry (fst T (Δ[0] : SSet.{u}) ≫ b))) := swapCurry_swapCurry _
  rw [hfaces, LeanFormalizations.Quasicategories.boundaryOneOfVertices_face] at h
  by_cases hi : i = 0
  · simp only [hi, ite_true] at h ⊢
    have h' := curry_injective h
    have hepi : Epi (fst T (Δ[0] : SSet.{u})) :=
      epi_of_epi_fac (lift_fst (𝟙 T) (stdSimplex.isTerminalObj₀.from T))
    exact ((cancel_epi (fst T (Δ[0] : SSet.{u}))).1 h').symm
  · simp only [hi, ite_false] at h ⊢
    have h' := curry_injective h
    have hepi : Epi (fst T (Δ[0] : SSet.{u})) :=
      epi_of_epi_fac (lift_fst (𝟙 T) (stdSimplex.isTerminalObj₀.from T))
    exact ((cancel_epi (fst T (Δ[0] : SSet.{u}))).1 h').symm

private theorem eval_boundaryPair₀ {T U : SSet.{u}} (a b : T ⟶ U) :
    boundaryPair a b ≫ evalAtVertex v₀ U = a := by simpa using eval_boundaryPair a b 1

private theorem eval_boundaryPair₁ {T U : SSet.{u}} (a b : T ⟶ U) :
    boundaryPair a b ≫ evalAtVertex v₁ U = b := by simpa using eval_boundaryPair a b 0

private theorem boundaryExp_hom_ext {T U : SSet.{u}} {f g : T ⟶ (ihom B).obj U}
    (h₀ : f ≫ evalAtVertex v₀ U = g ≫ evalAtVertex v₀ U)
    (h₁ : f ≫ evalAtVertex v₁ U = g ≫ evalAtVertex v₁ U) : f = g := by
  apply swapCurry_injective
  apply boundary_hom_ext
  · simp only [face_swapCurry, show yonedaEquiv b₀ = v₀ from rfl, h₀]
  · simp only [face_swapCurry, show yonedaEquiv b₁ = v₁ from rfl, h₁]

private def constExp (A T : SSet.{u}) : T ⟶ (ihom A).obj T := curry (snd A T)

private theorem constExp_eval {A T : SSet.{u}} (a : A _⦋0⦌) :
    constExp A T ≫ evalAtVertex a T = 𝟙 T := by
  rw [comp_evalAtVertex, constExp, uncurry_curry, lift_snd]

private theorem constExp_natural {T T' : SSet.{u}} (A : SSet.{u}) (f : T ⟶ T') :
    constExp A T ≫ (ihom A).map f = f ≫ constExp A T' := by
  rw [constExp, constExp, ← curry_natural_right, ← curry_natural_left, whiskerLeft_snd]

private abbrev exp (A X : SSet.{u}) := (ihom A).obj X

private def endValues {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    X ⟶ exp B (exp K X) :=
  boundaryPair (constExp K X) (r ≫ curry p)

private def baseValues {K X S : SSet.{u}} (r : X ⟶ S) :
    X ⟶ exp I (exp K S) :=
  r ≫ constExp K S ≫ constExp I (exp K S)

private def conditions {K X S : SSet.{u}} (r : X ⟶ S) :
    exp I (exp K X) ⟶ exp B (exp K X) ⊗ exp I (exp K S) :=
  lift ((pre j).app (exp K X)) ((ihom I).map ((ihom K).map r))

private def values {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    X ⟶ exp B (exp K X) ⊗ exp I (exp K S) :=
  lift (endValues r p) (baseValues r)

/-- The free vertex and its relative fat cylinder to the product diagram `p` over `S`. -/
def obj {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) : SSet.{u} :=
  pullback (values r p) (conditions r)

/-- The projection from the parametrized overcategory to its free vertex. -/
def projection {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    obj r p ⟶ X :=
  pullback.fst (values r p) (conditions r)

private def path {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    obj r p ⟶ exp I (exp K X) :=
  pullback.snd (values r p) (conditions r)

private theorem path_res {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    path r p ≫ (pre j).app (exp K X) = projection r p ≫ endValues r p := by
  simpa only [obj, projection, path, lift_fst, Category.assoc, conditions, values] using
    congrArg (fun f ↦ f ≫ fst _ _) (pullback.condition (f := values r p) (g := conditions r)).symm

private theorem path_base {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    path r p ≫ (ihom I).map ((ihom K).map r) = projection r p ≫ baseValues r := by
  simpa only [obj, projection, path, lift_snd, Category.assoc, conditions, values] using
    congrArg (fun f ↦ f ≫ snd _ _) (pullback.condition (f := values r p) (g := conditions r)).symm

private def assemble {K X S T : SSet.{u}} {r : X ⟶ S} {p : K ⊗ S ⟶ X}
    (x : T ⟶ X) (h : T ⟶ exp I (exp K X))
    (hres : h ≫ (pre j).app (exp K X) = x ≫ endValues r p)
    (hbase : h ≫ (ihom I).map ((ihom K).map r) = x ≫ baseValues r) :
    T ⟶ obj r p :=
  pullback.lift x h (by apply CartesianMonoidalCategory.hom_ext <;> simp [values, conditions, hres, hbase])

@[reassoc (attr := simp)]
private theorem assemble_projection {K X S T : SSet.{u}} {r : X ⟶ S} {p : K ⊗ S ⟶ X}
    (x : T ⟶ X) (h : T ⟶ exp I (exp K X)) (hres) (hbase) :
    assemble (r := r) (p := p) x h hres hbase ≫ projection r p = x := pullback.lift_fst ..

@[reassoc (attr := simp)]
private theorem assemble_path {K X S T : SSet.{u}} {r : X ⟶ S} {p : K ⊗ S ⟶ X}
    (x : T ⟶ X) (h : T ⟶ exp I (exp K X)) (hres) (hbase) :
    assemble (r := r) (p := p) x h hres hbase ≫ path r p = h := pullback.lift_snd ..

private theorem obj_hom_ext {K X S T : SSet.{u}} {r : X ⟶ S} {p : K ⊗ S ⟶ X}
    {f g : T ⟶ obj r p} (h₀ : f ≫ projection r p = g ≫ projection r p)
    (h₁ : f ≫ path r p = g ≫ path r p) : f = g := pullback.hom_ext h₀ h₁

private theorem map_res {K X Y S : SSet.{u}} (q : X ⟶ Y)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) :
    endValues (q ≫ r) p ≫ (ihom B).map ((ihom K).map q) = q ≫ endValues r (p ≫ q) := by
  apply boundaryExp_hom_ext
  · simp only [Category.assoc, ihom_map_comp_evalAtVertex, endValues,
      eval_boundaryPair₀, reassoc_of% eval_boundaryPair₀, constExp_natural]
  · simp only [Category.assoc, ihom_map_comp_evalAtVertex, endValues,
      eval_boundaryPair₁, reassoc_of% eval_boundaryPair₁, curry_natural_right]

/-- Postcomposition on parametrized overcategories. -/
def map {K X Y S : SSet.{u}} (q : X ⟶ Y)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) : obj (q ≫ r) p ⟶ obj r (p ≫ q) :=
  assemble (projection (q ≫ r) p ≫ q) (path (q ≫ r) p ≫ (ihom I).map ((ihom K).map q))
    (by rw [Category.assoc, (pre j).naturality ((ihom K).map q), ← Category.assoc,
      path_res, Category.assoc, map_res, Category.assoc])
    (by rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, path_base]
        simp only [baseValues, Category.assoc])

@[reassoc (attr := simp)]
theorem map_projection {K X Y S : SSet.{u}} (q : X ⟶ Y)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) :
    map q r p ≫ projection r (p ≫ q) = projection (q ≫ r) p ≫ q := by simp [map]

@[reassoc (attr := simp)]
private theorem map_path {K X Y S : SSet.{u}} (q : X ⟶ Y)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) :
    map q r p ≫ path r (p ≫ q) = path (q ≫ r) p ≫ (ihom I).map ((ihom K).map q) := by
  simp [map]

/-! ### Cartesian lifting -/

private theorem interval_vertex_cases (v : I.{u} _⦋0⦌) :
    v = j.app _ v₀ ∨ v = j.app _ v₁ := by
  have hv : v ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 1 (by decide)]
    trivial
  let vb : B.{u} _⦋0⦌ := ⟨v, hv⟩
  rcases boundary_vertex_cases vb with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

private theorem path_eval₀ {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    path r p ≫ evalAtVertex (j.app _ v₀) (exp K X) = projection r p ≫ constExp K X := by
  rw [← pre_eval j v₀, ← Category.assoc, path_res, Category.assoc, endValues,
    eval_boundaryPair₀]

private theorem path_eval₁ {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    path r p ≫ evalAtVertex (j.app _ v₁) (exp K X) = projection r p ≫ r ≫ curry p := by
  rw [← pre_eval j v₁, ← Category.assoc, path_res, Category.assoc, endValues,
    eval_boundaryPair₁]

private def markedBoundaryPair {T U : MarkedSSet.{u}} (a b : T ⟶ U) :
    T ⟶ flatExp B U where
  hom := boundaryPair a.hom b.hom
  map_mem {e} he k := by
    rcases boundary_vertex_cases k with rfl | rfl
    · rw [Category.assoc, eval_boundaryPair₀]
      exact a.map_mem he
    · rw [Category.assoc, eval_boundaryPair₁]
      exact b.map_mem he

private def markedConstExp (K : SSet.{u}) (X : MarkedSSet.{u}) :
    X ⟶ flatExp K X where
  hom := constExp K X.obj
  map_mem {e} he k := by
    rw [Category.assoc, constExp_eval, Category.comp_id]
    exact he

/-- The condition on the product diagram in HTT Lemma 5.2.5.4. -/
def IsPointwiseCartesian {K X Y S : SSet.{u}} (q : X ⟶ Y) (p : K ⊗ S ⟶ X) : Prop :=
  ∀ (k : K _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ S),
    IsCartesianEdge q (e ≫ lift (SSet.const k) (𝟙 S) ≫ p)

theorem isPointwiseCartesian_iff {K X Y S : SSet.{u}} (q : X ⟶ Y) (p : K ⊗ S ⟶ X) :
    IsPointwiseCartesian q p ↔
      ∀ (k : K _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ S),
        IsCartesianEdge q (e ≫ lift (SSet.const k) (𝟙 S) ≫ p) :=
  Iff.rfl

open MarkedSSet (natural naturalHom sharp sharpHomEquiv)

private def markedFixed {K X Y S : SSet.{u}} {q : X ⟶ Y} (hq : IsCartesianFibration q)
    {p : K ⊗ S ⟶ X} (hp : IsPointwiseCartesian q p) :
    sharp.obj S ⟶ flatExp K (natural q hq) where
  hom := curry p
  map_mem {e} _ k := by
    change (e ≫ curry p) ≫ evalAtVertex k X ∈ (natural q hq).marked
    rw [Category.assoc, comp_evalAtVertex, uncurry_curry]
    exact hp k e

private abbrev markedObj {K X Y S : SSet.{u}} {q : X ⟶ Y} (hq : IsCartesianFibration q)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) :=
  (natural q hq).comap (projection (q ≫ r) p)

private def markedPath {K X Y S : SSet.{u}} {q : X ⟶ Y} (hq : IsCartesianFibration q)
    (r : Y ⟶ S) {p : K ⊗ S ⟶ X} (hp : IsPointwiseCartesian q p) :
    markedObj hq r p ⟶ flatExp I (flatExp K (natural q hq)) where
  hom := path (q ≫ r) p
  map_mem {e} he v k := by
    change ((e ≫ path (q ≫ r) p) ≫ evalAtVertex v (exp K X)) ≫ evalAtVertex k X ∈
      (natural q hq).marked
    rcases interval_vertex_cases v with rfl | rfl
    · rw [Category.assoc, Category.assoc, reassoc_of% path_eval₀, constExp_eval, Category.comp_id]
      exact he
    · rw [Category.assoc, Category.assoc, reassoc_of% path_eval₁]
      change IsCartesianEdge q
        (e ≫ projection (q ≫ r) p ≫ q ≫ r ≫ curry p ≫ evalAtVertex k X)
      simp only [comp_evalAtVertex, uncurry_curry]
      simpa only [Category.assoc] using hp k (e ≫ projection (q ≫ r) p ≫ q ≫ r)

private def sharpPath {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    sharp.obj (obj r p) ⟶ flatExp I (flatExp K (sharp.obj X)) where
  hom := path r p
  map_mem _ _ _ := trivial

private def markedEndValues {K X Y S : SSet.{u}} {q : X ⟶ Y}
    (hq : IsCartesianFibration q) (r : Y ⟶ S) {p : K ⊗ S ⟶ X}
    (hp : IsPointwiseCartesian q p) :
    natural q hq ⟶ flatExp B (flatExp K (natural q hq)) :=
  markedBoundaryPair (markedConstExp K _) (naturalHom q hq ≫ sharp.map r ≫ markedFixed hq hp)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rlp_markedMap {K X Y S : SSet.{u}} {q : X ⟶ Y}
    (hq : IsCartesianFibration q) (r : Y ⟶ S) {p : K ⊗ S ⟶ X}
    (hp : IsPointwiseCartesian q p) :
    MarkedSSet.markedAnodyne.rlp ((sharpHomEquiv (markedObj hq r p) (obj r (p ≫ q))).symm
      (map q r p)) := by
  let Q := naturalHom q hq
  let qK := flatExpMap K Q
  let m := ((sharpHomEquiv (markedObj hq r p) (obj r (p ≫ q))).symm (map q r p))
  let px := (natural q hq).comapHom (projection (q ≫ r) p)
  let py := sharp.map (projection r (p ≫ q))
  intro A C f hf
  constructor
  intro a b sq
  have hsq : a ≫ px ≫ Q = f ≫ b ≫ py := by
    rw [← (show m ≫ py = px ≫ Q from MarkedSSet.hom_ext (map_projection _ _ _)),
      ← Category.assoc, sq.w, Category.assoc]
  let sqX : CommSq (a ≫ px) f Q (b ≫ py) := ⟨by simpa only [Category.assoc] using hsq⟩
  obtain ⟨x⟩ := ((MarkedSSet.rlp_markedAnodyne_naturalHom hq) f hf).sq_hasLift sqX |>.exists_lift
  have hx₀ : f.hom ≫ x.l.hom = a.hom ≫ projection (q ≫ r) p :=
    congrArg MarkedSSet.Hom.hom x.fac_left
  have hx₁ : x.l.hom ≫ q = b.hom ≫ projection r (p ≫ q) :=
    congrArg MarkedSSet.Hom.hom x.fac_right
  let ends := markedEndValues hq r hp
  let ym := sharpPath r (p ≫ q)
  let xm := markedPath hq r hp
  let v : C ⟶ relativeRestrictionTarget j qK :=
    pullback.lift (x.l ≫ ends) (b ≫ ym) (by
      apply MarkedSSet.hom_ext
      change (x.l.hom ≫ endValues (q ≫ r) p) ≫ (ihom B).map ((ihom K).map q) =
        (b.hom ≫ path r (p ≫ q)) ≫ (pre j).app (exp K Y)
      simp only [Category.assoc, map_res]
      rw [path_res, ← Category.assoc, hx₁, Category.assoc])
  have sqH : CommSq (a ≫ xm) f (relativeRestriction j qK) v := ⟨by
    apply pullback.hom_ext
    · simp only [Category.assoc, relativeRestriction, v, pullback.lift_fst]
      apply MarkedSSet.hom_ext
      change a.hom ≫ path (q ≫ r) p ≫ (pre j).app (exp K X) =
        f.hom ≫ x.l.hom ≫ endValues (q ≫ r) p
      rw [path_res, ← Category.assoc, ← Category.assoc, hx₀]
    · simp only [Category.assoc, relativeRestriction, v, pullback.lift_snd]
      apply MarkedSSet.hom_ext
      change a.hom ≫ path (q ≫ r) p ≫ (ihom I).map ((ihom K).map q) =
        f.hom ≫ b.hom ≫ path r (p ≫ q)
      rw [← map_path, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun k : A ⟶ _ ↦ k.hom ≫ path r (p ≫ q)) sq.w⟩
  have rh := rlp_relativeRestriction j qK
    (MarkedSSet.rlp_markedAnodyne_flatExpMap K (MarkedSSet.rlp_markedAnodyne_naturalHom hq))
  obtain ⟨h⟩ := (rh f hf).sq_hasLift sqH |>.exists_lift
  have hh₀ : f.hom ≫ h.l.hom = a.hom ≫ path (q ≫ r) p :=
    congrArg MarkedSSet.Hom.hom h.fac_left
  have hh₁ : h.l.hom ≫ (pre j).app (exp K X) = x.l.hom ≫ endValues (q ≫ r) p := by
    have hh := congrArg (fun g ↦ g ≫ pullback.fst (flatExpMap B qK) (flatExpPre j _)) h.fac_right
    simp only [Category.assoc, relativeRestriction, v, pullback.lift_fst] at hh
    exact congrArg MarkedSSet.Hom.hom hh
  have hh₂ : h.l.hom ≫ (ihom I).map ((ihom K).map q) = b.hom ≫ path r (p ≫ q) := by
    have hh := congrArg (fun g ↦ g ≫ pullback.snd (flatExpMap B qK) (flatExpPre j _)) h.fac_right
    simp only [Category.assoc, relativeRestriction, v, pullback.lift_snd] at hh
    exact congrArg MarkedSSet.Hom.hom hh
  have hb : h.l.hom ≫ (ihom I).map ((ihom K).map (q ≫ r)) =
      x.l.hom ≫ baseValues (K := K) (q ≫ r) := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, hh₂, Category.assoc, path_base]
    simpa only [baseValues, Category.assoc] using
      (congrArg (fun g ↦ g ≫ baseValues (K := K) r) hx₁).symm
  let lift' : C ⟶ markedObj hq r p :=
    { hom := assemble x.l.hom h.l.hom hh₁ hb
      map_mem := fun {e} he ↦ by
        change e ≫ assemble x.l.hom h.l.hom hh₁ hb ≫ projection (q ≫ r) p ∈ (natural q hq).marked
        rw [assemble_projection]
        exact x.l.map_mem he }
  exact ⟨⟨lift', MarkedSSet.hom_ext (obj_hom_ext
    (by simpa only [MarkedSSet.comp_hom, lift', Category.assoc, assemble_projection] using hx₀)
    (by simpa only [MarkedSSet.comp_hom, lift', Category.assoc, assemble_path] using hh₀)),
    MarkedSSet.hom_ext (obj_hom_ext
      (by
        change (assemble x.l.hom h.l.hom hh₁ hb ≫ map q r p) ≫ projection r (p ≫ q) =
          b.hom ≫ projection r (p ≫ q)
        simpa only [Category.assoc, map_projection, assemble_projection_assoc] using hx₁)
      (by
        change (assemble x.l.hom h.l.hom hh₁ hb ≫ map q r p) ≫ path r (p ≫ q) =
          b.hom ≫ path r (p ≫ q)
        simpa only [Category.assoc, map_path, assemble_path_assoc] using hh₂))⟩⟩

/-- HTT Lemma 5.2.5.4. For a pointwise Cartesian product diagram, the map of parametrized
overcategories is a Cartesian fibration. Its Cartesian edges are detected at the free vertex. -/
theorem isCartesianFibration_map {K X Y S : SSet.{u}} {q : X ⟶ Y}
    (hq : IsCartesianFibration q) (r : Y ⟶ S) (p : K ⊗ S ⟶ X)
    (hp : IsPointwiseCartesian q p) :
    IsCartesianFibration (map q r p) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ obj (q ≫ r) p,
        IsCartesianEdge (map q r p) e ↔ IsCartesianEdge q (e ≫ projection (q ≫ r) p) := by
  obtain ⟨hf, he⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff (markedObj hq r p)
    (map q r p)).1 (rlp_markedMap hq r hp)
  exact ⟨hf, fun e ↦ (he e).symm⟩

/-! ### Representation by the relative fat join -/

open RelativeFatJoin (pairs first second cylinder cylinderOver cylinderProjection)

/-- The product `K × S` with its projection to `S`. -/
abbrev productOver (K S : SSet.{u}) : Over S :=
  Over.mk (snd K S)

private def pairsIso {Z S : SSet.{u}} (K : SSet.{u}) (a : Z ⟶ S) :
    pairs (Over.mk a) (productOver K S) ≅ K ⊗ Z := by
  change pullback a (snd K S) ≅ K ⊗ Z
  exact
    { hom := lift (pullback.snd a (snd K S) ≫ fst K S) (pullback.fst a (snd K S))
      inv := pullback.lift (snd K Z) (lift (fst K Z) (snd K Z ≫ a)) (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply CartesianMonoidalCategory.hom_ext
          · simp
          · simpa using pullback.condition (f := a) (g := snd K S)
      inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp }

private def cylinderIso {Z S : SSet.{u}} (K : SSet.{u}) (a : Z ⟶ S) :
    cylinder (Over.mk a) (productOver K S) ≅ K ⊗ (I ⊗ Z) :=
  whiskerRightIso (pairsIso K a) I ≪≫ (α_ K Z I) ≪≫ (Iso.refl K ⊗ᵢ β_ Z I)

@[reassoc (attr := simp)]
private theorem cylinderIso_fst {Z S : SSet.{u}} (K : SSet.{u}) (a : Z ⟶ S) :
    (cylinderIso K a).hom ≫ fst K (I ⊗ Z) =
      fst _ _ ≫ second (Over.mk a) (productOver K S) ≫ fst K S := by
  simp [cylinderIso, pairsIso, second]

@[reassoc (attr := simp)]
private theorem cylinderIso_snd_fst {Z S : SSet.{u}} (K : SSet.{u}) (a : Z ⟶ S) :
    (cylinderIso K a).hom ≫ snd K (I ⊗ Z) ≫ fst I Z = snd _ _ := by
  simp [cylinderIso]

@[reassoc (attr := simp)]
private theorem cylinderIso_snd_snd {Z S : SSet.{u}} (K : SSet.{u}) (a : Z ⟶ S) :
    (cylinderIso K a).hom ≫ snd K (I ⊗ Z) ≫ snd I Z =
      fst _ _ ≫ first (Over.mk a) (productOver K S) := by
  simp [cylinderIso, pairsIso, first]

private def pathCylinderEquiv {K Z S X : SSet.{u}} (a : Z ⟶ S) :
    (Z ⟶ exp I (exp K X)) ≃ (cylinder (Over.mk a) (productOver K S) ⟶ X) where
  toFun h := (cylinderIso K a).hom ≫ uncurry (uncurry h)
  invFun c := curry (curry ((cylinderIso K a).inv ≫ c))
  left_inv h := by
    dsimp only
    rw [Iso.inv_hom_id_assoc, curry_uncurry, curry_uncurry]
  right_inv c := by
    dsimp only
    rw [uncurry_curry, uncurry_curry, Iso.hom_inv_id_assoc]

private theorem pathCylinderEquiv_natural {K Z S X Y : SSet.{u}} (a : Z ⟶ S)
    (h : Z ⟶ exp I (exp K X)) (g : X ⟶ Y) :
    pathCylinderEquiv a (h ≫ (ihom I).map ((ihom K).map g)) = pathCylinderEquiv a h ≫ g := by
  change (cylinderIso K a).hom ≫ uncurry (uncurry (h ≫ (ihom I).map ((ihom K).map g))) = _
  simp only [uncurry_natural_right, Category.assoc, pathCylinderEquiv, Equiv.coe_fn_mk]

private def cylinderEndpoint {K Z S : SSet.{u}} (a : Z ⟶ S) (v : I.{u} _⦋0⦌) :
    pairs (Over.mk a) (productOver K S) ⟶ cylinder (Over.mk a) (productOver K S) :=
  lift (𝟙 _) (SSet.const v)

private def endpointInclusion {K Z S : SSet.{u}} (a : Z ⟶ S) :
    pairs (Over.mk a) (productOver K S) ⟶ K ⊗ Z :=
  (pairsIso K a).hom

private theorem cylinder_endpoint {K Z S X : SSet.{u}} (a : Z ⟶ S)
    (h : Z ⟶ exp I (exp K X)) (v : I.{u} _⦋0⦌) :
    cylinderEndpoint a v ≫ pathCylinderEquiv a h =
      endpointInclusion a ≫ uncurry (h ≫ evalAtVertex v (exp K X)) := by
  change cylinderEndpoint a v ≫ (cylinderIso K a).hom ≫ uncurry (uncurry h) = _
  rw [comp_evalAtVertex, uncurry_natural_left]
  simp only [← Category.assoc]
  congr 1

private theorem interval_vertex₀ :
    j.app _ v₀ = stdSimplex.obj₀Equiv.{u}.symm 0 := by
  rw [← SSet.yonedaEquiv_comp, show b₀ ≫ j = stdSimplex.δ (1 : Fin 2) from boundary.ι_ι _,
    stdSimplex.δ_one_eq_const, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

private theorem interval_vertex₁ :
    j.app _ v₁ = stdSimplex.obj₀Equiv.{u}.symm 1 := by
  rw [← SSet.yonedaEquiv_comp, show b₁ ≫ j = stdSimplex.δ (0 : Fin 2) from boundary.ι_ι _,
    stdSimplex.δ_zero_eq_const, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

private theorem cylinder_endpoint₀ {K Z S X : SSet.{u}} (a : Z ⟶ S)
    (h : Z ⟶ exp I (exp K X)) :
    SSet.ι₀ ≫ pathCylinderEquiv a h =
      endpointInclusion a ≫ uncurry (h ≫ evalAtVertex (j.app _ v₀) (exp K X)) := by
  rw [← cylinder_endpoint, interval_vertex₀]
  rfl

private theorem cylinder_endpoint₁ {K Z S X : SSet.{u}} (a : Z ⟶ S)
    (h : Z ⟶ exp I (exp K X)) :
    SSet.ι₁ ≫ pathCylinderEquiv a h =
      endpointInclusion a ≫ uncurry (h ≫ evalAtVertex (j.app _ v₁) (exp K X)) := by
  rw [← cylinder_endpoint, interval_vertex₁]
  rfl

private theorem endpointInclusion_const {K Z S X : SSet.{u}} (a : Z ⟶ S) (x : Z ⟶ X) :
    endpointInclusion (K := K) a ≫ uncurry (x ≫ constExp K X) =
      first (Over.mk a) (productOver K S) ≫ x := by
  rw [uncurry_natural_left, constExp, uncurry_curry]
  simp [endpointInclusion, pairsIso, first]

private theorem endpointInclusion_fixed {K Z S X : SSet.{u}} (a : Z ⟶ S)
    (p : K ⊗ S ⟶ X) :
    endpointInclusion a ≫ uncurry (a ≫ curry p) =
      second (Over.mk a) (productOver K S) ≫ p := by
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [endpointInclusion, pairsIso, second]
  · change ((pairsIso K a).hom ≫ K ◁ a) ≫ snd K S =
      pullback.snd a (snd K S) ≫ snd K S
    simpa [pairsIso] using pullback.condition (f := a) (g := snd K S)

private theorem pathCylinderEquiv_base {K Z S : SSet.{u}} (a : Z ⟶ S) :
    pathCylinderEquiv (K := K) a (a ≫ constExp K S ≫ constExp I (exp K S)) =
      cylinderProjection (Over.mk a) (productOver K S) := by
  change (cylinderIso K a).hom ≫ uncurry (uncurry (a ≫ constExp K S ≫ constExp I (exp K S))) = _
  simp only [constExp, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
    whiskerLeft_snd_assoc]
  exact cylinderIso_snd_snd_assoc K a a

private theorem cylinder_endpoints_iff {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (x : Z ⟶ X) (hx : x ≫ r = a)
    (h : Z ⟶ exp I (exp K X)) :
    (SSet.ι₀ ≫ pathCylinderEquiv a h = first (Over.mk a) (productOver K S) ≫ x ∧
      SSet.ι₁ ≫ pathCylinderEquiv a h = second (Over.mk a) (productOver K S) ≫ p) ↔
      h ≫ (pre j).app (exp K X) = x ≫ endValues r p := by
  rw [cylinder_endpoint₀, cylinder_endpoint₁, ← endpointInclusion_const,
    ← endpointInclusion_fixed]
  have hi : IsIso (endpointInclusion (K := K) a) := by
    change IsIso (pairsIso K a).hom
    infer_instance
  rw [cancel_epi, cancel_epi]
  constructor
  · rintro ⟨h₀, h₁⟩
    apply boundaryExp_hom_ext
    · rw [Category.assoc, pre_eval, Category.assoc, endValues, eval_boundaryPair₀]
      exact uncurry_injective h₀
    · rw [Category.assoc, pre_eval, Category.assoc, endValues, eval_boundaryPair₁,
        ← Category.assoc, hx]
      exact uncurry_injective h₁
  · intro hh
    constructor <;> apply congrArg uncurry
    · rw [← pre_eval j v₀, ← Category.assoc, hh, Category.assoc, endValues, eval_boundaryPair₀]
    · rw [← pre_eval j v₁, ← Category.assoc, hh, Category.assoc, endValues, eval_boundaryPair₁,
        ← Category.assoc, hx]

private theorem cylinder_over_iff {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (x : Z ⟶ X) (hx : x ≫ r = a) (h : Z ⟶ exp I (exp K X)) :
    pathCylinderEquiv a h ≫ r = cylinderProjection (Over.mk a) (productOver K S) ↔
      h ≫ (ihom I).map ((ihom K).map r) = x ≫ baseValues (K := K) r := by
  rw [← pathCylinderEquiv_natural, ← pathCylinderEquiv_base, (pathCylinderEquiv a).injective.eq_iff,
    baseValues, ← Category.assoc, ← Category.assoc, hx, Category.assoc]

/-- The parametrized overcategory, viewed over the base of the product diagram. -/
abbrev overObj {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) : Over S :=
  Over.mk (projection r p ≫ r)

/-- The free-vertex projection as a map over the base. -/
def projectionOver {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    overObj r p ⟶ Over.mk r :=
  Over.homMk (projection r p) rfl

/-- The induced map of parametrized overcategories as a map over the base. -/
def mapOver {K X Y S : SSet.{u}} (q : X ⟶ Y)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) : overObj (q ≫ r) p ⟶ overObj r (p ≫ q) :=
  Over.homMk (map q r p) (by
    change map q r p ≫ projection r (p ≫ q) ≫ r = projection (q ≫ r) p ≫ q ≫ r
    rw [map_projection_assoc])

@[simp]
theorem projectionOver_left {K X S : SSet.{u}} (r : X ⟶ S) (p : K ⊗ S ⟶ X) :
    (projectionOver r p).left = projection r p := by
  simp only [projectionOver, Over.homMk_left]

@[simp]
theorem mapOver_left {K X Y S : SSet.{u}} (q : X ⟶ Y)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) :
    (mapOver q r p).left = map q r p := by
  simp only [mapOver, Over.homMk_left]

/-- The relative fat join maps whose restriction to the fixed right input is the diagram. -/
abbrev Extensions {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S) :=
  {d : RelativeFatJoin.obj (Over.mk a) (productOver K S) ⟶ Over.mk r //
    RelativeFatJoin.inrOver (Over.mk a) (productOver K S) ≫ d = Over.homMk p hp}

private def toExtension {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S)
    (f : Over.mk a ⟶ overObj r p) : Extensions a r p hp := by
  let x := f.left ≫ projection r p
  let h := f.left ≫ path r p
  have hx : x ≫ r = a := by
    rw [show x = f.left ≫ projection r p from rfl, Category.assoc]
    exact Over.w f
  have hc := (cylinder_endpoints_iff a r p x hx h).2 (by
    simp only [h, x, Category.assoc, path_res])
  have hb := (cylinder_over_iff a r x hx h).2 (by
    simp only [h, x, Category.assoc, path_base])
  exact ⟨RelativeFatJoin.descOver _ _ (Over.homMk x hx)
    (Over.homMk (pathCylinderEquiv a h) hb) (Over.homMk p hp) hc.1 hc.2, by
      exact RelativeFatJoin.inrOver_descOver _ _ _ _ _ _ _⟩

private theorem toExtension_inl {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S)
    (f : Over.mk a ⟶ overObj r p) :
    RelativeFatJoin.inlOver (Over.mk a) (productOver K S) ≫ (toExtension a r p hp f).val =
      f ≫ projectionOver r p := by
  unfold toExtension
  dsimp only
  exact RelativeFatJoin.inlOver_descOver _ _ _ _ _ _ _

private theorem toExtension_middle_left {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S)
    (f : Over.mk a ⟶ overObj r p) :
    (RelativeFatJoin.middleOver (Over.mk a) (productOver K S) ≫
      (toExtension a r p hp f).val).left = pathCylinderEquiv a (f.left ≫ path r p) := by
  unfold toExtension
  dsimp only
  exact congrArg (·.left) (RelativeFatJoin.middleOver_descOver _ _ _ _ _ _ _)

private def fromExtension {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S)
    (d : Extensions a r p hp) : Over.mk a ⟶ overObj r p := by
  let x := (RelativeFatJoin.inlOver (Over.mk a) (productOver K S) ≫ d.val).left
  let c := RelativeFatJoin.middleOver (Over.mk a) (productOver K S) ≫ d.val
  let h : Z ⟶ exp I (exp K X) := (pathCylinderEquiv a).symm c.left
  have hh : pathCylinderEquiv a h = c.left := Equiv.apply_symm_apply _ _
  have hx : x ≫ r = a :=
    Over.w (RelativeFatJoin.inlOver (Over.mk a) (productOver K S) ≫ d.val)
  have hres := (cylinder_endpoints_iff a r p x hx h).1 (by
    rw [hh]
    constructor
    · change SSet.ι₀ ≫ RelativeFatJoin.middle _ _ ≫ d.val.left =
        first _ _ ≫ RelativeFatJoin.inl _ _ ≫ d.val.left
      exact RelativeFatJoin.ι₀_middle_assoc _ _ _
    · change SSet.ι₁ ≫ RelativeFatJoin.middle _ _ ≫ d.val.left = second _ _ ≫ p
      rw [RelativeFatJoin.ι₁_middle_assoc]
      exact congrArg ((second _ _) ≫ ·) (congrArg (·.left) d.property))
  have hbase := (cylinder_over_iff a r x hx h).1 (by rw [hh]; exact Over.w c)
  exact Over.homMk (assemble x h hres hbase) (by
    change assemble x h hres hbase ≫ projection r p ≫ r = a
    simpa only [assemble_projection_assoc] using hx)

/-- The pullback construction represents extension along the relative fat join
with the product diagram. -/
def homEquiv {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S) :
    (Over.mk a ⟶ overObj r p) ≃ Extensions a r p hp where
  toFun := toExtension a r p hp
  invFun := fromExtension a r p hp
  left_inv f := by
    apply Over.OverMorphism.ext
    apply obj_hom_ext
    · simp only [fromExtension, Over.homMk_left, assemble_projection, toExtension_inl]
      rfl
    · simp only [fromExtension, Over.homMk_left, assemble_path,
        toExtension_middle_left, Equiv.symm_apply_apply]
  right_inv d := by
    apply Subtype.ext
    apply RelativeFatJoin.hom_ext_over
    · apply Over.OverMorphism.ext
      simp [fromExtension, toExtension]
    · apply Over.OverMorphism.ext
      simp [fromExtension, toExtension]
    · exact (toExtension a r p hp (fromExtension a r p hp d)).property.trans d.property.symm

/-- The representing equivalence recovers the free-vertex projection by restricting
to the left input of the relative fat join. -/
theorem homEquiv_inl {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S)
    (f : Over.mk a ⟶ overObj r p) :
    RelativeFatJoin.inlOver (Over.mk a) (productOver K S) ≫ (homEquiv a r p hp f).val =
      f ≫ projectionOver r p :=
  toExtension_inl a r p hp f

private theorem homEquiv_middle_left {K Z X S : SSet.{u}} (a : Z ⟶ S)
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S)
    (f : Over.mk a ⟶ overObj r p) :
    (RelativeFatJoin.middleOver (Over.mk a) (productOver K S) ≫
      (homEquiv a r p hp f).val).left = pathCylinderEquiv a (f.left ≫ path r p) :=
  toExtension_middle_left a r p hp f

/-- Postcomposition on the parametrized overcategory postcomposes the represented relative
fat join map. -/
theorem homEquiv_map {K Z X Y S : SSet.{u}} (a : Z ⟶ S) (q : X ⟶ Y)
    (r : Y ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ (q ≫ r) = snd K S)
    (f : Over.mk a ⟶ overObj (q ≫ r) p) :
    (homEquiv a r (p ≫ q) ((Category.assoc _ _ _).trans hp) (f ≫ mapOver q r p)).val =
      (homEquiv a (q ≫ r) p hp f).val ≫ Over.homMk (V := Over.mk r) q rfl := by
  apply RelativeFatJoin.hom_ext_over
  · rw [homEquiv_inl, ← Category.assoc, homEquiv_inl, Category.assoc, Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    exact map_projection q r p
  · apply Over.OverMorphism.ext
    rw [← Category.assoc (RelativeFatJoin.middleOver (Over.mk a) (productOver K S))
      (homEquiv a (q ≫ r) p hp f).val _, homEquiv_middle_left]
    conv_rhs => rw [Over.comp_left, homEquiv_middle_left]
    change pathCylinderEquiv a ((f.left ≫ map q r p) ≫ path r (p ≫ q)) =
      pathCylinderEquiv a (f.left ≫ path (q ≫ r) p) ≫ q
    rw [Category.assoc, map_path, ← Category.assoc, pathCylinderEquiv_natural]
  · rw [← Category.assoc (RelativeFatJoin.inrOver (Over.mk a) (productOver K S))
      (homEquiv a (q ≫ r) p hp f).val _, (homEquiv a (q ≫ r) p hp f).property]
    exact (homEquiv a r (p ≫ q) _ (f ≫ mapOver q r p)).property

private def probePairsMap {K Z W S : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    pairs (Over.mk a) (productOver K S) ⟶ pairs (Over.mk b) (productOver K S) :=
  pullback.lift (f := b) (g := snd K S) (pullback.fst _ _ ≫ f.left) (pullback.snd _ _) (by
    rw [Category.assoc, show f.left ≫ b = a from Over.w f]
    exact pullback.condition)

@[reassoc (attr := simp)]
private theorem probePairsMap_first {K Z W S : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    probePairsMap (K := K) f ≫ first (Over.mk b) (productOver K S) =
      first (Over.mk a) (productOver K S) ≫ f.left := pullback.lift_fst ..

@[reassoc (attr := simp)]
private theorem probePairsMap_second {K Z W S : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    probePairsMap (K := K) f ≫ second (Over.mk b) (productOver K S) =
      second (Over.mk a) (productOver K S) := pullback.lift_snd ..

private def probeCylinderMap {K Z W S : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    cylinderOver (Over.mk a) (productOver K S) ⟶
      cylinderOver (Over.mk b) (productOver K S) :=
  Over.homMk (probePairsMap f ▷ I) (by
    change (probePairsMap (K := K) f ▷ I) ≫ fst _ _ ≫ first _ _ ≫ b = fst _ _ ≫ first _ _ ≫ a
    simp only [whiskerRight_fst_assoc, probePairsMap_first_assoc,
      show f.left ≫ b = a from Over.w f])

/-- A map of probes over `S` induces a map of their relative fat joins with the fixed
product diagram. -/
def mapProbe {K Z W S : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    RelativeFatJoin.obj (Over.mk a) (productOver K S) ⟶
      RelativeFatJoin.obj (Over.mk b) (productOver K S) :=
  RelativeFatJoin.descOver _ _
    (f ≫ RelativeFatJoin.inlOver (Over.mk b) (productOver K S))
    (probeCylinderMap f ≫ RelativeFatJoin.middleOver _ _)
    (RelativeFatJoin.inrOver (Over.mk b) (productOver K S))
    (by
      change SSet.ι₀ ≫ (probePairsMap (K := K) f ▷ I) ≫ RelativeFatJoin.middle _ _ =
        first _ _ ≫ f.left ≫ RelativeFatJoin.inl _ _
      rw [SSet.ι₀_comp_assoc, RelativeFatJoin.ι₀_middle, probePairsMap_first_assoc])
    (by
      change SSet.ι₁ ≫ (probePairsMap (K := K) f ▷ I) ≫ RelativeFatJoin.middle _ _ =
        second _ _ ≫ RelativeFatJoin.inr _ _
      rw [SSet.ι₁_comp_assoc, RelativeFatJoin.ι₁_middle, probePairsMap_second_assoc])

private theorem probeCylinderMap_iso {K Z W S : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) :
    (probeCylinderMap (K := K) f).left ≫ (cylinderIso K b).hom =
      (cylinderIso K a).hom ≫ K ◁ (I ◁ f.left) := by
  change (probePairsMap f ▷ I) ≫ (cylinderIso K b).hom =
    (cylinderIso K a).hom ≫ K ◁ (I ◁ (f.left : Z ⟶ W))
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem pathCylinderEquiv_precomp {K Z W S X : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (f : Over.mk a ⟶ Over.mk b) (h : W ⟶ exp I (exp K X)) :
    pathCylinderEquiv a (f.left ≫ h) = (probeCylinderMap (K := K) f).left ≫ pathCylinderEquiv b h := by
  change (cylinderIso K a).hom ≫ uncurry (uncurry (f.left ≫ h)) =
    (probeCylinderMap f).left ≫ (cylinderIso K b).hom ≫ uncurry (uncurry h)
  rw [← Category.assoc, probeCylinderMap_iso, Category.assoc, uncurry_natural_left, uncurry_natural_left]

/-- The representing equivalence is natural under change of probe over the base. -/
theorem homEquiv_precomp {K Z W X S : SSet.{u}} {a : Z ⟶ S} {b : W ⟶ S}
    (r : X ⟶ S) (p : K ⊗ S ⟶ X) (hp : p ≫ r = snd K S)
    (f : Over.mk a ⟶ Over.mk b) (g : Over.mk b ⟶ overObj r p) :
    (homEquiv a r p hp (f ≫ g)).val = mapProbe f ≫ (homEquiv b r p hp g).val := by
  apply RelativeFatJoin.hom_ext_over
  · rw [homEquiv_inl, ← Category.assoc, mapProbe, RelativeFatJoin.inlOver_descOver]
    simp only [Category.assoc, homEquiv_inl]
  · apply Over.OverMorphism.ext
    rw [← Category.assoc _ (mapProbe f) _, mapProbe, RelativeFatJoin.middleOver_descOver,
      Category.assoc]
    rw [homEquiv_middle_left]
    conv_rhs => rw [Over.comp_left, homEquiv_middle_left]
    change pathCylinderEquiv a ((f.left ≫ g.left) ≫ path r p) =
      (probeCylinderMap f).left ≫ pathCylinderEquiv b (g.left ≫ path r p)
    rw [Category.assoc, pathCylinderEquiv_precomp]
  · rw [← Category.assoc, mapProbe, RelativeFatJoin.inrOver_descOver]
    exact (homEquiv a r p hp (f ≫ g)).property.trans (homEquiv b r p hp g).property.symm

end ParametrizedFatOvercategory
end
end HigherToposTheory
