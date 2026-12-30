module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive

import HigherToposTheory.Chapter5.ReflexiveCoequalizers
import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Classical projectivity via Set-valued simplicial colimits in an abelian category

Formalizes the first assertion of
[HTT Example 5.5.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530)
(April 9, 2017, printed p. 512) for an arbitrary abelian category `A`, with independent object
universe `u` and morphism universe `v`.

For an object `P : A`, classical projectivity (`CategoryTheory.Projective P`, equivalently
exactness of the additive covariant Hom functor `preadditiveCoyoneda.obj (op P)`) holds if and
only if the `Type v`-valued functor `coyoneda.obj (op P)` corepresented by `P` preserves ordinary
colimits of simplicial objects (`PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P))`).
Throughout, `coyoneda.obj (op P)` carries its original postcomposition maps.

* **Reverse direction (`projective_of_preservesSimplicialColimits`)**: works in any finitely
  complete category whose epimorphisms are regular. For an arrow `a` whose morphism is an
  effective epimorphism, `isColimitCechCocone` proves that the canonical augmentation
  `cechCocone a` of `a.cechNerve` is a colimit cocone. Joint surjectivity of a `Type v` colimit
  cocone then lifts any morphism `P ⟶ a.right` along `a.hom`
  (`exists_lift_of_preservesColimit_cechNerve`).
* **Forward direction (`preservesSimplicialColimits_of_projective`)**: uses the simplicial
  face-cofork reduction (`HigherToposTheory.faceCofork`,
  `HigherToposTheory.nonempty_isColimit_iff_faceCofork`,
  `HigherToposTheory.isReflexivePair_faces`). In an abelian category, the coequalizer of a
  reflexive pair `(d₀, d₁)` with common section `s` is a cokernel of `d₀ - d₁`; lifting `f - g`
  from projective `P` across that exact short complex and correcting by `(g - l ≫ d₁) ≫ s` yields
  a single morphism `h` realizing both faces (`exists_reflexivePair_lift_of_projective`). By
  `isColimitCoforkOfSurjectivePairs`, the mapped cofork in `Type v` is therefore colimiting.
* **Equivalence and exactness (`projective_iff_preservesSimplicialColimits`)**: combines the two
  implications and records the equivalent exactness formulations on `preadditiveCoyonedaObj P`
  and `preadditiveCoyoneda.obj (op P)` via
  `CategoryTheory.preservesFiniteColimits_preadditiveCoyonedaObj_of_projective`, as well as
  preservation of simplicial colimits by `forget AddCommGrpCat.{u}` via
  `AddCommGrpCat.coyonedaObjIsoForget` (`preservesSimplicialColimits_forget_addCommGrpCat`).

The Set-to-Spaces realization warning and the ∞-categorical statement on simplicial objects of `A`
are separate assertions of HTT Example 5.5.8.21 and are not treated here.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Preadditive
open scoped Simplicial

universe w v' u' v u

namespace HigherToposTheory.AbelianSimplicialProjectivity

noncomputable section

section CechReverse

variable {C : Type u} [Category.{v} C]

section Arrow

variable (a : Arrow C)
variable [∀ n : ℕ, HasWidePullback.{0} a.right (fun _ : Fin (n + 1) => a.left) (fun _ => a.hom)]

/-- The augmentation cocone on the Čech nerve `a.cechNerve` with apex `a.right` and legs from
`a.augmentedCechNerve`. -/
abbrev cechCocone : Cocone a.cechNerve where
  pt := a.right
  ι := a.augmentedCechNerve.hom

private def vertexIn : a.left ⟶ a.cechNerve.obj (op ⦋0⦌) :=
  WidePullback.lift a.hom (fun _ => 𝟙 _) (by simp)

private def proj (j : SimplexCategoryᵒᵖ) (i : Fin (j.unop.len + 1)) :
    a.cechNerve.obj j ⟶ a.left :=
  WidePullback.π _ i

private theorem proj_vertexIn (j : SimplexCategoryᵒᵖ) (i : Fin (j.unop.len + 1)) :
    proj a j i ≫ vertexIn a = a.cechNerve.map (SimplexCategory.const ⦋0⦌ j.unop i).op := by
  apply WidePullback.hom_ext
  · intro k
    simp [proj, vertexIn, Arrow.cechNerve]
  · simp [proj, vertexIn, Arrow.cechNerve]

private def leg0 (c : Cocone a.cechNerve) : a.left ⟶ c.pt :=
  vertexIn a ≫ c.ι.app (op ⦋0⦌)

private theorem proj_leg0 (c : Cocone a.cechNerve) (j : SimplexCategoryᵒᵖ)
    (i : Fin (j.unop.len + 1)) : proj a j i ≫ leg0 a c = c.ι.app j := by
  rw [leg0, ← Category.assoc, proj_vertexIn]
  exact c.w _

private theorem compat (c : Cocone a.cechNerve) {Z : C} (f g : Z ⟶ a.left)
    (h : f ≫ a.hom = g ≫ a.hom) : f ≫ leg0 a c = g ≫ leg0 a c := by
  let pair : Fin 2 → (Z ⟶ a.left) := fun i => if i = 0 then f else g
  let E : Z ⟶ a.cechNerve.obj (op ⦋1⦌) :=
    WidePullback.lift (f ≫ a.hom) pair (fun i => by
      dsimp [pair]
      split
      · rfl
      · exact h.symm)
  have h0 : E ≫ proj a (op ⦋1⦌) 0 = f := by simp [E, proj, pair]
  have h1 : E ≫ proj a (op ⦋1⦌) 1 = g := by simp [E, proj, pair]
  rw [← h0, ← h1, Category.assoc, Category.assoc, proj_leg0, proj_leg0]

/-- For an effective epimorphism `a.hom`, the canonical augmentation cocone `cechCocone a` exhibits
`a.right` as the colimit of `a.cechNerve`. -/
def isColimitCechCocone [EffectiveEpi a.hom] : IsColimit (cechCocone a) where
  desc c := (show a.right ⟶ c.pt from EffectiveEpi.desc a.hom (leg0 a c) (compat a c))
  fac c j := by
    change WidePullback.base (fun _ : Fin (j.unop.len + 1) => a.hom) ≫
      EffectiveEpi.desc a.hom (leg0 a c) (compat a c) = _
    rw [← WidePullback.π_arrow (fun _ : Fin (j.unop.len + 1) => a.hom) 0, Category.assoc,
      EffectiveEpi.fac]
    exact proj_leg0 a c j 0
  uniq c m hm := by
    apply EffectiveEpi.uniq a.hom (leg0 a c) (compat a c)
    have h := hm (op ⦋0⦌)
    change WidePullback.base (fun _ : Fin 1 => a.hom) ≫ m = _ at h
    dsimp [leg0]
    rw [← h, ← Category.assoc]
    simp [vertexIn]

/-- If `coyoneda.obj (op P)` preserves the colimit of the Čech nerve of an effective epimorphism
`a.hom`, then every morphism `P ⟶ a.right` factors through `a.hom`. -/
theorem exists_lift_of_preservesColimit_cechNerve (P : C) [EffectiveEpi a.hom]
    [PreservesColimit a.cechNerve (coyoneda.obj (op P))] (f : P ⟶ a.right) :
    ∃ l : P ⟶ a.left, l ≫ a.hom = f := by
  let hc := isColimitOfPreserves (coyoneda.obj (op P)) (isColimitCechCocone a)
  obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit hc f
  refine ⟨g ≫ proj a j 0, ?_⟩
  change (g ≫ WidePullback.π _ 0) ≫ a.hom = f
  rw [Category.assoc, WidePullback.π_arrow]
  exact hg

end Arrow

/-- In any finitely complete category whose epimorphisms are regular, preservation of
`SimplexCategoryᵒᵖ`-indexed colimits by `coyoneda.obj (op P)` implies that `P` is projective. -/
theorem projective_of_preservesSimplicialColimits [HasFiniteLimits C] [IsRegularEpiCategory C]
    (P : C) [PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P))] :
    Projective P where
  factors f e _ := by
    let a := Arrow.mk e
    let _ : EffectiveEpi a.hom := (regularEpiOfEpi e).effectiveEpi
    exact exists_lift_of_preservesColimit_cechNerve a P f

end CechReverse

section FaceCoforkForward

/-- Any finite-colimit-preserving functor preserves colimits of simplicial objects, because the
colimit of a simplicial object in an ordinary category is computed by its degree-one face
cofork. -/
theorem preservesSimplicialColimits_of_preservesFiniteColimits
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (G : C ⥤ D)
    [PreservesFiniteColimits G] : PreservesColimitsOfShape SimplexCategoryᵒᵖ G where
  preservesColimit := ⟨fun {c} hc => by
    apply (HigherToposTheory.nonempty_isColimit_iff_faceCofork (G.mapCocone c)).2
    obtain ⟨h⟩ := (HigherToposTheory.nonempty_isColimit_iff_faceCofork c).1 ⟨hc⟩
    exact ⟨isColimitCoforkMapOfIsColimit G _ h⟩⟩

/-- A `Type v` cofork `c` on `(d₀, d₁)` is a colimit cofork whenever `c.π` is surjective and every
pair of elements in the same fiber of `c.π` arises as `(d₀ a, d₁ a)` for a single element `a`. -/
def isColimitCoforkOfSurjectivePairs {X Y : Type v}
    {d₀ d₁ : X ⟶ Y} (c : Cofork d₀ d₁)
    (hs : Function.Surjective c.π)
    (hp : ∀ x y, c.π x = c.π y → ∃ a, d₀ a = x ∧ d₁ a = y) :
    IsColimit c := by
  let desc (t : Cofork d₀ d₁) : c.pt ⟶ t.pt := ↾fun z => t.π (Classical.choose (hs z))
  have fac (t : Cofork d₀ d₁) : c.π ≫ desc t = t.π := by
    apply ConcreteCategory.hom_ext
    intro x
    change t.π (Classical.choose (hs (c.π x))) = t.π x
    obtain ⟨a, hx, hy⟩ := hp _ _ (Classical.choose_spec (hs (c.π x)))
    rw [← hx, ← hy]
    exact ConcreteCategory.congr_hom t.condition a
  refine Cofork.IsColimit.mk c desc fac ?_
  intro t m hm
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨x, rfl⟩ := hs z
  exact (ConcreteCategory.congr_hom hm x).trans
    (ConcreteCategory.congr_hom (fac t) x).symm

/-- In an abelian category, if `c` is a colimit cofork of a reflexive pair `(d₀, d₁)` and `P` is
projective, any two morphisms `f, g : P ⟶ X₀` equalized by `c.π` have a common lift `h : P ⟶ X₁`
with `h ≫ d₀ = f` and `h ≫ d₁ = g`. -/
theorem exists_reflexivePair_lift_of_projective {A : Type u} [Category.{v} A] [Abelian A]
    {X₁ X₀ P : A} [Projective P]
    {d₀ d₁ : X₁ ⟶ X₀} [IsReflexivePair d₀ d₁]
    {c : Cofork d₀ d₁} (hc : IsColimit c)
    {f g : P ⟶ X₀} (hfg : f ≫ c.π = g ≫ c.π) :
    ∃ h : P ⟶ X₁, h ≫ d₀ = f ∧ h ≫ d₁ = g := by
  obtain ⟨s, hs₀, hs₁⟩ := IsReflexivePair.common_section d₀ d₁
  let S := ShortComplex.mk (d₀ - d₁) c.π (by rw [sub_comp, c.condition, sub_self])
  have hS : S.Exact := S.exact_of_g_is_cokernel (isColimitCokernelCoforkOfCofork hc)
  have hz : (f - g) ≫ S.g = 0 := by
    change (f - g) ≫ c.π = 0
    rw [sub_comp, hfg, sub_self]
  let l := hS.liftFromProjective (f - g) hz
  have hl := hS.liftFromProjective_comp (f - g) hz
  change l ≫ (d₀ - d₁) = f - g at hl
  rw [comp_sub] at hl
  refine ⟨l + (g - l ≫ d₁) ≫ s, ?_, ?_⟩
  · rw [add_comp, Category.assoc, hs₀, Category.comp_id]
    calc
      l ≫ d₀ + (g - l ≫ d₁) = (l ≫ d₀ - l ≫ d₁) + g := by abel
      _ = f := by rw [hl, sub_add_cancel]
  · rw [add_comp, Category.assoc, hs₁, Category.comp_id]
    abel

/-- Forward direction of HTT Example 5.5.8.21 (first assertion): in an abelian category `A`, if
`P : A` is projective, then `coyoneda.obj (op P)` preserves colimits of simplicial objects. -/
theorem preservesSimplicialColimits_of_projective {A : Type u} [Category.{v} A] [Abelian A]
    (P : A) [Projective P] :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) where
  preservesColimit {K} := ⟨fun {c} hc => by
    apply (HigherToposTheory.nonempty_isColimit_iff_faceCofork
      ((coyoneda.obj (op P)).mapCocone c)).2
    obtain ⟨hc₀⟩ := (HigherToposTheory.nonempty_isColimit_iff_faceCofork c).1 ⟨hc⟩
    let _ := HigherToposTheory.isReflexivePair_faces K
    let ep : Epi (HigherToposTheory.faceCofork c).π := epi_of_isColimit_cofork hc₀
    refine ⟨isColimitCoforkOfSurjectivePairs
      (HigherToposTheory.faceCofork ((coyoneda.obj (op P)).mapCocone c)) ?_ ?_⟩
    · intro z
      let z' : P ⟶ (HigherToposTheory.faceCofork c).pt := z
      let l := @Projective.factorThru _ _ P _ _ inferInstance z'
        (HigherToposTheory.faceCofork c).π ep
      refine ⟨l, ?_⟩
      change l ≫ (HigherToposTheory.faceCofork c).π = z'
      exact @Projective.factorThru_comp _ _ P _ _ inferInstance z'
        (HigherToposTheory.faceCofork c).π ep
    · intro f g hfg
      change f ≫ (HigherToposTheory.faceCofork c).π =
        g ≫ (HigherToposTheory.faceCofork c).π at hfg
      exact exists_reflexivePair_lift_of_projective hc₀ hfg⟩

end FaceCoforkForward

section Equivalence

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- **HTT Example 5.5.8.21, first assertion.** In an arbitrary abelian category `A`, an object `P`
is projective in the classical sense if and only if the `Type v`-valued corepresented functor
`coyoneda.obj (op P)` preserves colimits of simplicial objects. -/
theorem projective_iff_preservesSimplicialColimits (P : A) :
    Projective P ↔ PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) :=
  ⟨fun _ => preservesSimplicialColimits_of_projective P,
    fun _ => projective_of_preservesSimplicialColimits P⟩

/-- Characterization via finite-colimit preservation of `preadditiveCoyonedaObj P`, using
`CategoryTheory.preservesFiniteColimits_preadditiveCoyonedaObj_of_projective`. -/
theorem preservesFiniteColimits_preadditiveCoyonedaObj_iff_preservesSimplicialColimits (P : A) :
    PreservesFiniteColimits (preadditiveCoyonedaObj P) ↔
      PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) :=
  ⟨fun _ =>
      let _ : Projective P := projective_of_preservesFiniteColimits_preadditiveCoyonedaObj P
      preservesSimplicialColimits_of_projective P,
    fun _ =>
      let _ : Projective P := projective_of_preservesSimplicialColimits P
      CategoryTheory.preservesFiniteColimits_preadditiveCoyonedaObj_of_projective P⟩

/-- Exactness form of HTT Example 5.5.8.21 (first assertion): the `AddCommGrpCat.{v}`-valued
covariant Hom functor `preadditiveCoyoneda.obj (op P)` preserves homology (is exact) if and only
if `coyoneda.obj (op P)` preserves colimits of simplicial objects. -/
theorem preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits (P : A) :
    (preadditiveCoyoneda.obj (op P)).PreservesHomology ↔
      PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) := by
  rw [← projective_iff_preservesSimplicialColimits]
  constructor
  · intro h
    have hcolim : PreservesFiniteColimits (preadditiveCoyoneda.obj (op P)) :=
      Functor.preservesFiniteColimits_of_preservesHomology (preadditiveCoyoneda.obj (op P))
    have hepi : (preadditiveCoyoneda.obj (op P)).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_preserves_shortExact_right _
        ((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 hcolim)
    exact (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).2 hepi
  · intro hP
    let _ : (preadditiveCoyoneda.obj (op P)).PreservesEpimorphisms :=
      (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).1 hP
    exact Functor.preservesHomology_of_preservesEpis_and_kernels (preadditiveCoyoneda.obj (op P))

/-- Finite-limit and finite-colimit exactness form on `preadditiveCoyoneda.obj (op P)`. -/
theorem exact_preadditiveCoyoneda_iff_preservesSimplicialColimits (P : A) :
    (PreservesFiniteLimits (preadditiveCoyoneda.obj (op P)) ∧
        PreservesFiniteColimits (preadditiveCoyoneda.obj (op P))) ↔
      PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P)) :=
  ⟨fun ⟨_, _⟩ =>
      (preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits P).1 inferInstance,
    fun h =>
      let _ := (preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits P).2 h
      ⟨Functor.preservesFiniteLimits_of_preservesHomology _,
        Functor.preservesFiniteColimits_of_preservesHomology _⟩⟩

end Equivalence

section AbForget

/-- The universe-lifted free cyclic group `ULift.{u} ℤ` is projective in `AddCommGrpCat.{u}`,
using corepresentability of the forgetful functor (`AddCommGrpCat.coyonedaObjIsoForget`). -/
theorem projective_addCommGrpCat_ulift_int :
    Projective (AddCommGrpCat.of (ULift.{u} ℤ)) where
  factors {E X} f e _ := by
    let α := AddCommGrpCat.coyonedaObjIsoForget.{u}
    obtain ⟨b, hb⟩ := (AddCommGrpCat.epi_iff_surjective e).1 inferInstance (α.hom.app X f)
    refine ⟨α.inv.app E b, ?_⟩
    have hnat := ConcreteCategory.congr_hom (α.inv.naturality e) b
    change α.inv.app X (e b) = α.inv.app E b ≫ e at hnat
    rw [← hnat, hb]
    exact ConcreteCategory.congr_hom (α.hom_inv_id_app X) f

/-- The forgetful functor `AddCommGrpCat.{u} ⥤ Type u` preserves colimits of simplicial objects at
every universe `u`, via `AddCommGrpCat.coyonedaObjIsoForget`. -/
theorem preservesSimplicialColimits_forget_addCommGrpCat :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ (forget AddCommGrpCat.{u}) := by
  let _ : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) := projective_addCommGrpCat_ulift_int.{u}
  let _ := preservesSimplicialColimits_of_projective (AddCommGrpCat.of (ULift.{u} ℤ))
  exact preservesColimitsOfShape_of_natIso AddCommGrpCat.coyonedaObjIsoForget.{u}

/-- Composing any finite-colimit-preserving functor into `AddCommGrpCat.{v}` with the forgetful
functor `AddCommGrpCat.{v} ⥤ Type v` yields a functor preserving simplicial colimits. -/
theorem preservesSimplicialColimits_comp_forget_addCommGrpCat
    {C : Type u} [Category.{w} C] (F : C ⥤ AddCommGrpCat.{v}) [PreservesFiniteColimits F] :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ (F ⋙ forget AddCommGrpCat.{v}) := by
  let _ := preservesSimplicialColimits_of_preservesFiniteColimits F
  let _ := preservesSimplicialColimits_forget_addCommGrpCat.{v}
  infer_instance

end AbForget

end

end HigherToposTheory.AbelianSimplicialProjectivity
