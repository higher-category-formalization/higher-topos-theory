module

public import HigherToposTheory.Chapter1.CoherentNerveCounitNonKan
public import HigherToposTheory.Chapter3.FullyFaithfulNerve
public import HigherToposTheory.Chapter4.MixedCoherentNerveCounit
public import HigherToposTheory.Chapter4.NecklaceCubes
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
public import LeanFormalizations.Quasicategories.StandardFatPointJoinEquivalence
import all HigherToposTheory.Chapter4.MixedCoherentNerveCounit
import all LeanFormalizations.Quasicategories.RightMappingComparison
import all LeanFormalizations.Quasicategories.StandardFatPointJoinEquivalence

/-!
# The enriched coherent nerve counit without local fibrancy

The unrestricted enriched counit comparison goes beyond the assertion for fibrant
simplicial categories in HTT Warning 1.2.3.3 (printed p. 29). We follow the additional
argument of [@u9lyfish](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3574#issuecomment-8129442704).

First, `NecklaceContraction.unit_categorical` proves that the actual adjunction unit
is a categorical equivalence on necklaces. The homotopy extends each path in a flag by all intervals from vertices at time one
to its right endpoint. This construction is compatible with repeated vertices.

Next, `CounitPresentation` transfers the Dugger–Spivak strict-fiber comparison
along the realized unit and @Yonoha's right-mapping lift, formalized by @Dharmavati213.
The resulting weak equivalence factors through that lift, so the lift is split epic
in the Kan homotopy category. Its composite with the counit is already invertible.
This proves `coherentNerveCounit_isGeometricEquivalence_unrestricted` and its
mixed-universe counterpart. It does not assert that the nerve is a quasicategory.
-/

@[expose] public section

open CategoryTheory Opposite SSet EnrichedCategory MonoidalCategory
open HigherToposTheory.EndpointChain (Index)
open HigherToposTheory.NecklaceCubes
open scoped Simplicial

universe u

namespace HigherToposTheory.NecklaceContraction

noncomputable section

variable {T : NecklaceShape.{u}} {J K : Type u} [LinearOrder J] [LinearOrder K]
variable (f : J →o Index.{u} T.dim) (t : J →o Fin 2) {i j : J}

/-- Extend the flag level indexed by the source path `P` at time `t`. -/
def extend (P : SimplicialThickening.Path i j) (Q : NecklacePath T (f i) (f j)) :
    NecklacePath T (f i) (f j) where
  I := Q.I ∪ {x | ∃ a ∈ P.I, t a = 1 ∧ f a ≤ x ∧ x ≤ f j}
  left := Or.inl Q.left
  right := Or.inl Q.right
  left_le := by
    rintro x (hx | ⟨a, ha, _, h, _⟩)
    · exact Q.left_le x hx
    · exact (f.monotone (P.left_le _ ha)).trans h
  le_right := by
    rintro x (hx | ⟨_, _, _, _, h⟩)
    · exact Q.le_right x hx
    · exact h
  joint_mem p hp h₁ h₂ := Or.inl (Q.joint_mem p hp h₁ h₂)

theorem extend_mono {P P' : SimplicialThickening.Path i j}
    {Q Q' : NecklacePath T (f i) (f j)} (h : P.I ⊆ P'.I) (h' : Q ≤ Q') :
    extend f t P Q ≤ extend f t P' Q' := by
  apply NecklacePath.le_iff.mpr
  rintro x (hx | ⟨a, ha, hax⟩)
  · exact Or.inl (NecklacePath.le_iff.mp h' hx)
  · exact Or.inr ⟨a, h ha, hax⟩

theorem extend_comp {a b c : SimplicialThickening J} (P : a ⟶ b) (R : b ⟶ c)
    (Q : NecklacePath T (f a.as) (f b.as)) (S : NecklacePath T (f b.as) (f c.as)) :
    extend f t (P ≫ R) (Q.comp S) = (extend f t P Q).comp (extend f t R S) := by
  apply NecklacePath.ext
  ext x
  constructor
  · rintro ((h | h) | ⟨z, hz | hz, ht, h₁, h₂⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases le_total x (f b.as) with h | h
      · exact Or.inl (Or.inr ⟨z, hz, ht, h₁, h⟩)
      · have hb : t b.as = 1 :=
          le_antisymm (Fin.le_last _) (ht ▸ t.monotone (P.le_right _ hz))
        exact Or.inr (Or.inr ⟨b.as, R.left, hb, h, h₂⟩)
    · exact Or.inr (Or.inr ⟨z, hz, ht, h₁, h₂⟩)
  · rintro ((h | ⟨z, hz, ht, h₁, h₂⟩) | (h | ⟨z, hz, ht, h₁, h₂⟩))
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨z, Or.inl hz, ht, h₁, h₂.trans (f.monotone (SimplicialThickening.Path.le R))⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨z, Or.inr hz, ht, h₁, h₂⟩

theorem extend_image (g : K →o J) {a b : SimplicialThickening K} (P : a ⟶ b)
    (Q : NecklacePath T (f (g a.as)) (f (g b.as))) :
    extend (f.comp g) (t.comp g) P Q =
      extend f t ((SimplicialThickening.functorMap g a b).obj P) Q := by
  apply NecklacePath.ext
  ext x
  constructor
  · rintro (h | ⟨z, hz, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g z, ⟨z, hz, rfl⟩, h⟩
  · rintro (h | ⟨_, ⟨z, hz, rfl⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, h⟩

variable (F : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Vertex T))

/-- Vertex string of a simplex in the coherent nerve. -/
def string : J →o Index.{u} T.dim where
  toFun i := (F.obj ⟨i⟩).as
  monotone' := by
    intro i j h
    let P : SimplicialThickening.mk i ⟶ SimplicialThickening.mk j :=
      ⟨Set.Icc i j, ⟨le_rfl, h⟩, ⟨h, le_rfl⟩, fun _ hx ↦ hx.1, fun _ hx ↦ hx.2⟩
    let Q : (nerve (NecklacePath T (F.obj ⟨i⟩).as (F.obj ⟨j⟩).as)) _⦋0⦌ :=
      (F.map ⟨i⟩ ⟨j⟩).app _ ((Functor.const _).obj P)
    exact (Q.obj 0).le

def flagMap (a b : SimplicialThickening J) :
    nerve (a ⟶ b) ⟶ nerve (NecklacePath T (string F a.as) (string F b.as)) where
  app n := ↾fun P ↦
    let Q : (nerve (NecklacePath T (string F a.as) (string F b.as))).obj n :=
      (F.map a b).app n P
    { obj := fun l ↦ extend (string F) t (P.obj l) (Q.obj l)
      map := fun h ↦ homOfLE (extend_mono _ _ (leOfHom (P.map h).hom) (Q.map h).le) }
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro P
    have h := ConcreteCategory.congr_hom ((F.map a b).naturality g) P
    apply nerve.ext_of_isThin
    funext l
    exact congrArg (fun Q : (nerve (NecklacePath T (string F a.as) (string F b.as))).obj m ↦
      extend (string F) t ((nerve (a ⟶ b) |>.map g P).obj l) (Q.obj l)) h

/-- The simplex at time `t`. -/
def deform : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Vertex T) where
  obj := F.obj
  map := flagMap t F
  map_id a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext l
    exact NecklacePath.eq_single _
  map_comp a b c := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp a b c) n) p
    apply nerve.ext_of_isThin
    funext l
    have e := congrArg (fun Q : (nerve (NecklacePath T (string F a.as) (string F c.as))).obj n ↦
      extend (string F) t (p.1.obj l ≫ p.2.obj l) (Q.obj l)) h
    exact e.trans (extend_comp _ _ _ _ _ _)

theorem deform_comp (g : K →o J) :
    deform (t.comp g) ((SimplicialThickening.functor g).comp SSet.{u} F) =
      (SimplicialThickening.functor g).comp SSet.{u} (deform t F) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ ?_)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro P
  apply nerve.ext_of_isThin
  funext l
  exact extend_image (string F) t g (P.obj l) _

def maximal : EnrichedFunctor SSet.{u} (SimplicialThickening J) (Vertex T) where
  obj i := ⟨f i.as⟩
  map a b := nerveMap
    { obj := fun P ↦ NecklacePath.top (f.monotone (SimplicialThickening.Path.le P))
      map := fun _ ↦ 𝟙 _ }
  map_id a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply nerve.ext_of_isThin
    funext l
    exact NecklacePath.eq_single _
  map_comp a b c := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    funext l
    refine le_antisymm ?_ (NecklacePath.le_top (f.monotone (SimplicialThickening.Path.le (p.1.obj l ≫ p.2.obj l))) _)
    apply NecklacePath.le_iff.mpr
    rintro x ⟨hx, hy⟩
    exact (le_total x (f b.as)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨h, hy⟩)

theorem deform_zero : deform (OrderHom.const J 0) F = F := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ ?_)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro P
  apply nerve.ext_of_isThin
  funext l
  apply NecklacePath.ext
  ext x
  constructor
  · rintro (h | ⟨_, _, h, _⟩)
    · exact h
    · exact absurd h (by decide : (0 : Fin 2) ≠ 1)
  · exact fun h ↦ Or.inl h

theorem deform_one : deform (OrderHom.const J 1) F = maximal (string F) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ ?_)
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro P
  apply nerve.ext_of_isThin
  funext l
  refine le_antisymm (NecklacePath.le_top ((string F).monotone (SimplicialThickening.Path.le (P.obj l))) _) ?_
  apply NecklacePath.le_iff.mpr
  exact fun _ h ↦ Or.inr ⟨a.as, (P.obj l).left, rfl, h⟩

variable (T)

def projection : simplicialNerveFunctor.obj (necklaceThickening T) ⟶ Δ[T.dim] where
  app _ := ↾fun F ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.Hom.mk
      ⟨fun i ↦ (string F ⟨i⟩).down, fun _ _ h ↦ (string F).monotone (show ULift.up _ ≤ ULift.up _ from h)⟩)
  naturality _ _ _ := by rfl

def sectionMap : (Δ[T.dim] : SSet.{u}) ⟶ simplicialNerveFunctor.obj (necklaceThickening T) where
  app _ := ↾fun s ↦ maximal (stdSimplex.objEquiv s).toOrderHom.uliftMap
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro s
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun a b ↦ ?_)
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    apply nerve.ext_of_isThin
    rfl

theorem sectionMap_projection : sectionMap T ≫ projection T = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply stdSimplex.objEquiv.injective
  ext i
  rfl

def prism : simplicialNerveFunctor.obj (necklaceThickening T) ⊗ Δ[1] ⟶
    simplicialNerveFunctor.obj (necklaceThickening T) where
  app _ := ↾fun s ↦ deform ((stdSimplex.objEquiv s.2).toOrderHom.comp
    ⟨ULift.down, fun _ _ h ↦ h⟩) s.1
  naturality _ _ g := by
    apply ConcreteCategory.hom_ext
    intro s
    exact deform_comp ((stdSimplex.objEquiv s.2).toOrderHom.comp
      ⟨ULift.down, fun _ _ h ↦ h⟩) s.1 g.unop.toOrderHom.uliftMap

open CartesianMonoidalCategory MonoidalClosed LeanFormalizations.Quasicategories

def cylinder : Δ[1] ⊗ simplicialNerveFunctor.obj (necklaceThickening T) ⟶
    simplicialNerveFunctor.obj (necklaceThickening T) :=
  (β_ _ _).hom ≫ prism T

theorem cylinder_zero : leftCylinderEndpoint 0 _ ≫ cylinder T = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact deform_zero s

theorem cylinder_one : leftCylinderEndpoint 1 _ ≫ cylinder T = projection T ≫ sectionMap T := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact deform_one s

theorem cylinder_vertex (a : (simplicialNerveFunctor.obj (necklaceThickening T)) _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ◁ (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)) ≫ cylinder T =
      snd (Δ[1] : SSet.{u}) Δ[0] ≫ SSet.const a := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun b c ↦ ?_)
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro P
  apply nerve.ext_of_isThin
  funext l
  exact (NecklacePath.eq_single _).trans (NecklacePath.eq_single _).symm

/-- Projection is a categorical equivalence. The homotopy runs from the identity
to the retraction, so we use the vertex-constant test in this orientation. -/
theorem projection_categorical : categoricalEquivalences (projection T) := by
  intro Q _
  let A := simplicialNerveFunctor.obj (necklaceThickening T)
  let G := hoFunctor ⋙ isomorphismClasses
  let p := (pre (projection T)).app Q
  let s := (pre (sectionMap T)).app Q
  have hp : p ≫ s = 𝟙 _ := by
    change (pre (projection T) ≫ pre (sectionMap T)).app Q = _
    rw [← pre_map, sectionMap_projection, pre_id]
    rfl
  have hs : G.map (s ≫ p) = 𝟙 _ := by
    change G.map ((pre (sectionMap T) ≫ pre (projection T)).app Q) = _
    have h := map_pre_eq_of_vertex_constant_homotopy (cylinder T) (𝟙 A)
      (cylinder_zero T) (cylinder_one T) (fun a ↦ by rw [Category.comp_id]; exact cylinder_vertex T a) Q
    rw [← pre_map, ← h, pre_id]
    exact G.map_id _
  have l : Function.LeftInverse (G.map s) (G.map p) := by
    intro x
    exact ConcreteCategory.congr_hom ((G.map_comp p s).symm.trans
      ((congrArg G.map hp).trans (G.map_id _))) x
  have r : Function.RightInverse (G.map s) (G.map p) :=
    fun x ↦ ConcreteCategory.congr_hom ((G.map_comp s p).symm.trans hs) x
  exact ⟨l.injective, r.surjective⟩

theorem necklaceUnit_projection : necklaceUnit T ≫ projection T = (necklaceInclusion T).hom := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply stdSimplex.objEquiv.injective
  ext i
  rfl

/-- The actual adjunction unit is a categorical equivalence on every necklace. -/
theorem unit_categorical :
    categoricalEquivalences (coherentRealizationAdjunction.unit.app (necklace T)) := by
  have h : categoricalEquivalences (necklaceUnit T) := by
    apply categoricalEquivalences.of_postcomp _ _ (projection_categorical T)
    rw [necklaceUnit_projection]
    exact (innerAnodyneExtensions_necklaceInclusion T).categoricalEquivalence
  have e : coherentRealizationAdjunction.unit.app (necklace T) ≫
      simplicialNerveFunctor.map (necklaceThickeningIso T).inv = necklaceUnit T := by
    exact (coherentRealizationAdjunction.homEquiv _ _).apply_symm_apply _
  apply categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso
    (simplicialNerveFunctor.map (necklaceThickeningIso T).inv))
  rwa [e]

end

end HigherToposTheory.NecklaceContraction

namespace HigherToposTheory.CounitPresentation

open LeanFormalizations.Quasicategories RightMappingComparison
open DoublyPointedSSet (realizedHomFunctor)

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "v" =>
  (coherentRealizationObjectsIso :
    coherentRealization ⋙ RightMappingComparison.objects ≅ RightMappingComparison.vertices)

/-- A simplicial category with a pair of marked nerve vertices. -/
structure Pair where
  cat : SmallSimplicialCategory.{u}
  x : (simplicialNerveFunctor.obj cat) _⦋0⦌
  y : (simplicialNerveFunctor.obj cat) _⦋0⦌

namespace Pair

def nervePair (D : Pair.{u}) : DoublyPointedSSet.{u} := ⟨simplicialNerveFunctor.obj D.cat, D.x, D.y⟩

abbrev A (D : Pair.{u}) := realizedHomFunctor.obj D.nervePair
abbrev B (D : Pair.{u}) :=
  coherentNerveVertexEquiv D.cat D.x ⟶[SSet.{u}] coherentNerveVertexEquiv D.cat D.y

structure Arrow (D E : Pair.{u}) where
  hom : D.cat ⟶ E.cat
  src : (simplicialNerveFunctor.map hom).app (op ⦋0⦌) D.x = E.x
  tgt : (simplicialNerveFunctor.map hom).app (op ⦋0⦌) D.y = E.y

variable {D E L : Pair.{u}}

def Arrow.mapN (g : D.Arrow E) : D.nervePair ⟶ E.nervePair :=
  DoublyPointedSSet.homMk (simplicialNerveFunctor.map g.hom) g.src g.tgt

abbrev Arrow.mapA (g : D.Arrow E) : D.A ⟶ E.A := realizedHomFunctor.map g.mapN

theorem Arrow.obj_eq (g : D.Arrow E)
    {x : (simplicialNerveFunctor.obj D.cat) _⦋0⦌} {y : (simplicialNerveFunctor.obj E.cat) _⦋0⦌}
    (h : (simplicialNerveFunctor.map g.hom).app (op ⦋0⦌) x = y) :
    g.hom.obj (coherentNerveVertexEquiv D.cat x) = coherentNerveVertexEquiv E.cat y :=
  (coherentNerveVertexEquiv_naturality g.hom x).symm.trans (congrArg _ h)

def Arrow.mapB (g : D.Arrow E) : D.B ⟶ E.B :=
  homMap g.hom (g.obj_eq g.src) (g.obj_eq g.tgt)

theorem Arrow.mapN_comp (g : D.Arrow E) (h : E.Arrow L) (k : D.Arrow L)
    (e : g.hom ≫ h.hom = k.hom) : g.mapN ≫ h.mapN = k.mapN :=
  DoublyPointedSSet.hom_ext ((simplicialNerveFunctor.map_comp _ _).symm.trans (congrArg simplicialNerveFunctor.map e))

theorem Arrow.mapB_comp (g : D.Arrow E) (h : E.Arrow L) (k : D.Arrow L)
    (e : g.hom ≫ h.hom = k.hom) : g.mapB ≫ h.mapB = k.mapB :=
  homMap_comp e _ _ _ _ _ _

abbrev lift (D : Pair.{u}) : rightMappingRealization.obj D.B ⟶ D.A :=
  coherentNerveCounitHomLift D.x D.y

theorem Arrow.naturality (g : D.Arrow E) :
    rightMappingRealization.map g.mapB ≫ E.lift = D.lift ≫ g.mapA := by
  obtain ⟨D, x, y⟩ := D
  obtain ⟨E, a, b⟩ := E
  obtain ⟨g, ha, hb⟩ := g
  change D ⟶ E at g
  change (simplicialNerveFunctor.map g).app (op ⦋0⦌) x = a at ha
  change (simplicialNerveFunctor.map g).app (op ⦋0⦌) y = b at hb
  subst a b
  exact coherentNerveCounitHomLift_naturality g x y

end Pair

def free (P : DoublyPointedSSet.{u}) : Pair.{u} where
  cat := coherentRealization.obj P.toSSet
  x := (coherentRealizationAdjunction.unit.app P.toSSet).app _ P.src
  y := (coherentRealizationAdjunction.unit.app P.toSSet).app _ P.tgt

def freeMap {P R : DoublyPointedSSet.{u}} (f : P ⟶ R) : (free P).Arrow (free R) where
  hom := coherentRealization.map f.hom
  src := by
    change ((coherentRealizationAdjunction.unit.app _ ≫
      simplicialNerveFunctor.map (coherentRealization.map f.hom)).app _ P.src) = _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentRealizationAdjunction.unit.naturality f.hom).symm _) _).trans ?_
    exact congrArg ((coherentRealizationAdjunction.unit.app R.toSSet).app _) f.map_src
  tgt := by
    change ((coherentRealizationAdjunction.unit.app _ ≫
      simplicialNerveFunctor.map (coherentRealization.map f.hom)).app _ P.tgt) = _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentRealizationAdjunction.unit.naturality f.hom).symm _) _).trans ?_
    exact congrArg ((coherentRealizationAdjunction.unit.app R.toSSet).app _) f.map_tgt

def unitMap (P : DoublyPointedSSet.{u}) : P ⟶ (free P).nervePair :=
  DoublyPointedSSet.homMk (coherentRealizationAdjunction.unit.app _) rfl rfl

variable {P R : DoublyPointedSSet.{u}} {D : Pair.{u}}

theorem adjoint_eq (a : P ⟶ D.nervePair) :
    coherentRealizationAdjunction.unit.app P.toSSet ≫ simplicialNerveFunctor.map
      ((coherentRealizationAdjunction.homEquiv _ D.cat).symm a.hom) = a.hom :=
  (coherentRealizationAdjunction.homEquiv _ D.cat).apply_symm_apply _

def adjoint (a : P ⟶ D.nervePair) : (free P).Arrow D where
  hom := (coherentRealizationAdjunction.homEquiv _ D.cat).symm a.hom
  src := (ConcreteCategory.congr_hom (NatTrans.congr_app (adjoint_eq a) _) P.src).trans a.map_src
  tgt := (ConcreteCategory.congr_hom (NatTrans.congr_app (adjoint_eq a) _) P.tgt).trans a.map_tgt

theorem adjoint_comp (f : P ⟶ R) (a : R ⟶ D.nervePair) :
    (freeMap f).hom ≫ (adjoint a).hom = (adjoint (f ≫ a)).hom :=
  (coherentRealizationAdjunction.homEquiv_naturality_left_symm f.hom a.hom).symm


def freeN : DoublyPointedSSet.{u} ⥤ DoublyPointedSSet.{u} where
  obj P := (free P).nervePair
  map f := (freeMap f).mapN
  map_id P := by
    apply DoublyPointedSSet.hom_ext
    exact (coherentRealization ⋙ simplicialNerveFunctor).map_id P.toSSet
  map_comp f g := by
    apply DoublyPointedSSet.hom_ext
    exact (coherentRealization ⋙ simplicialNerveFunctor).map_comp f.hom g.hom

def freeB : DoublyPointedSSet.{u} ⥤ SSet.{u} where
  obj P := (free P).B
  map f := (freeMap f).mapB
  map_id P := by
    have e : (freeMap (𝟙 P)).hom = 𝟙 (free P).cat := coherentRealization.map_id P.toSSet
    exact RightMappingComparison.homMap_id e _ _
  map_comp f g :=
    ((freeMap f).mapB_comp (freeMap g) (freeMap (f ≫ g))
      (coherentRealization.map_comp f.hom g.hom).symm).symm

abbrev freeA := freeN.{u} ⋙ realizedHomFunctor

theorem freeA_contractible (T : NecklaceShape.{u}) :
    IsWeaklyContractible (freeA.obj (necklaceShape T)) := by
  have h := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (NecklaceContraction.unit_categorical T)
  have ff := ((SimplicialMap.isGeometricEquivalence_iff _).mp h).1
  have w : simplicialGeometricWeakEquivalences (realizedHomFunctor.map
      (unitMap (necklaceShape T))) := by
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    exact (SimplicialMap.isFullyFaithful_iff toKanHomotopyCategory _).mp ff
      (necklaceShape T).src (necklaceShape T).tgt
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences w).mp
    (isWeaklyContractible_realizedHom_necklace T)

theorem freeB_eq (P : DoublyPointedSSet.{u}) :
    freeB.obj P = realizedHomFunctor.obj P := by
  change (coherentNerveVertexEquiv (coherentRealization.obj P.toSSet)
    ((coherentRealizationAdjunction.unit.app _).app _ P.src) ⟶[SSet.{u}]
    coherentNerveVertexEquiv (coherentRealization.obj P.toSSet)
    ((coherentRealizationAdjunction.unit.app _).app _ P.tgt)) = _
  rw [coherentNerveVertexEquiv_realizationUnit, coherentNerveVertexEquiv_realizationUnit]
  rfl

theorem right_contractible (T : NecklaceShape.{u}) :
    IsWeaklyContractible (rightMappingRealization.obj (freeB.obj (necklaceShape T))) := by
  rw [freeB_eq]
  apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
      (isIso_map_coherentRightMappingProjection _))).mpr
  exact isWeaklyContractible_realizedHom_necklace T

variable (D)

abbrev IndexCat := ShapedOver necklaceShape D.nervePair
abbrev shapes := shapedOverShape necklaceShape D.nervePair
abbrev middle := shapes D ⋙ freeA
abbrev right := shapes D ⋙ freeB ⋙ rightMappingRealization

def leftLeg : shapedOverHom necklaceShape D.nervePair ⟶ middle D where
  app a := realizedHomFunctor.map (unitMap (necklaceShape a.shape))
  naturality a b f := by
    change realizedHomFunctor.map f.hom.left ≫ realizedHomFunctor.map _ =
      realizedHomFunctor.map _ ≫ realizedHomFunctor.map (freeMap f.hom.left).mapN
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg realizedHomFunctor.map (DoublyPointedSSet.hom_ext
      (coherentRealizationAdjunction.unit.naturality f.hom.left.hom))

def rightLeg : right D ⟶ middle D where
  app a := (free (necklaceShape a.shape)).lift
  naturality _ _ f := (freeMap f.hom.left).naturality

theorem triangle {a b : IndexCat D} (f : a ⟶ b) :
    (freeMap f.hom.left).hom ≫ (adjoint b.arrow).hom = (adjoint a.arrow).hom := by
  rw [adjoint_comp, ShapedOver.w]

def middleCone : middle D ⟶ (Functor.const _).obj D.A where
  app a := (adjoint a.arrow).mapA
  naturality a b f := by
    change realizedHomFunctor.map (freeMap f.hom.left).mapN ≫
      realizedHomFunctor.map (adjoint b.arrow).mapN = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp]
    exact congrArg realizedHomFunctor.map
      (Pair.Arrow.mapN_comp _ _ (adjoint a.arrow) (triangle D f))

def rightCone : right D ⟶ (Functor.const _).obj (rightMappingRealization.obj D.B) where
  app a := rightMappingRealization.map (adjoint a.arrow).mapB
  naturality a b f := by
    change rightMappingRealization.map (freeMap f.hom.left).mapB ≫
      rightMappingRealization.map (adjoint b.arrow).mapB = _ ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp]
    exact congrArg rightMappingRealization.map
      (Pair.Arrow.mapB_comp _ _ (adjoint a.arrow) (triangle D f))

theorem leftLeg_middleCone :
    leftLeg D ≫ middleCone D = shapedOverCocone necklaceShape D.nervePair := by
  apply NatTrans.ext
  funext a
  change realizedHomFunctor.map (unitMap _) ≫
    realizedHomFunctor.map (adjoint a.arrow).mapN = realizedHomFunctor.map a.arrow
  rw [← Functor.map_comp]
  exact congrArg realizedHomFunctor.map (DoublyPointedSSet.hom_ext (adjoint_eq a.arrow))

theorem rightLeg_middleCone :
    rightLeg D ≫ middleCone D = rightCone D ≫ (Functor.const _).map D.lift := by
  apply NatTrans.ext
  funext a
  exact (adjoint a.arrow).naturality.symm

private local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A map of diagrams of contractible simplicial sets induces a weak equivalence
on nerves of their categories of simplices, by projection to the common index. -/
theorem map_weak {I : Type u} [Category.{u} I] {F G : I ⥤ SSet.{u}} (α : F ⟶ G)
    (hF : ∀ i, IsWeaklyContractible (F.obj i)) (hG : ∀ i, IsWeaklyContractible (G.obj i)) :
    simplicialGeometricWeakEquivalences (nerveMap (diagramSimplicesMap α)) := by
  apply simplicialGeometricWeakEquivalences.of_postcomp _ _
    (simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget G hG)
  exact simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesForget F hF

/-- Transfer the strict-fiber comparison along the realized unit. -/
theorem middle_weak :
    simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex (middleCone D)) := by
  have h := map_weak (leftLeg D) (fun a ↦ isWeaklyContractible_realizedHom_necklace a.shape)
    (fun a ↦ freeA_contractible a.shape)
  apply simplicialGeometricWeakEquivalences.of_precomp _ _ h
  rw [nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex, leftLeg_middleCone]
  exact (necklaceStrictFibersContractible.simplicialGeometricWeakEquivalences_shapedOver_zigzag
    D.nervePair).2

/-- Transfer to the right diagram and factor the last vertex map through the lift. -/
theorem right_weak :
    simplicialGeometricWeakEquivalences (diagramSimplicesLastVertex (rightCone D) ≫ D.lift) := by
  have h := map_weak (rightLeg D) (fun a ↦ right_contractible a.shape)
    (fun a ↦ freeA_contractible a.shape)
  rw [← diagramSimplicesLastVertex_comp_const_map, ← rightLeg_middleCone,
    ← nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h (middle_weak D)

/-- If both adjacent composites are invertible, the middle arrow is invertible. -/
private theorem middle_iso {K : Type*} [Category* K] {W X Y Z : K}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (a : IsIso (f ≫ g)) (b : IsIso (g ≫ h)) :
    IsIso g := by
  let l := inv (f ≫ g) ≫ f
  let r := h ≫ inv (g ≫ h)
  have hl : l ≫ g = 𝟙 _ := by simp [l]
  have hr : g ≫ r = 𝟙 _ := by simp [r, ← Category.assoc]
  have e : l = r := by
    calc
      l = l ≫ g ≫ r := by rw [hr, Category.comp_id]
      _ = r := by rw [← Category.assoc, hl, Category.id_comp]
  exact ⟨l, e.symm ▸ hr, hl⟩

theorem lift_weak : simplicialGeometricWeakEquivalences D.lift := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  apply middle_iso (toKanHomotopyCategory.map (diagramSimplicesLastVertex (rightCone D))) _
    (toKanHomotopyCategory.map (homMap (coherentRealizationAdjunction.counit.app D.cat)
      (coherentNerveVertexEquiv_apply D.x).symm (coherentNerveVertexEquiv_apply D.y).symm))
  · rw [← Functor.map_comp]
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
      (right_weak D)
  · rw [← Functor.map_comp, Pair.lift, coherentNerveCounitHomLift_comp]
    exact isIso_map_coherentRightMappingProjection _

theorem counit_weak :
    simplicialGeometricWeakEquivalences
      ((coherentRealizationAdjunction.counit.app D.cat).map
        (vertex coherentRealization v D.x) (vertex coherentRealization v D.y)) := by
  have h : simplicialGeometricWeakEquivalences
      (homMap (coherentRealizationAdjunction.counit.app D.cat)
        (coherentNerveVertexEquiv_apply D.x).symm (coherentNerveVertexEquiv_apply D.y).symm) := by
    apply simplicialGeometricWeakEquivalences.of_precomp _ _ (lift_weak D)
    rw [Pair.lift, coherentNerveCounitHomLift_comp,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    exact isIso_map_coherentRightMappingProjection _
  unfold homMap at h
  exact simplicialGeometricWeakEquivalences.of_postcomp _ _
    (simplicialGeometricWeakEquivalences.of_isIso _) h

end

end HigherToposTheory.CounitPresentation

namespace HigherToposTheory

open LeanFormalizations.Quasicategories RightMappingComparison

variable (D : SmallSimplicialCategory.{u})

/-- The actual enriched coherent nerve counit is a weak homotopy equivalence
on every hom object, without local fibrancy. -/
theorem coherentNerveCounit_geometricWeakEquivalence_unrestricted
    (a b : coherentRealization.obj (simplicialNerveFunctor.obj D)) :
    simplicialGeometricWeakEquivalences ((coherentRealizationAdjunction.counit.app D).map a b) := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective _ a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective _ b
  exact CounitPresentation.counit_weak ⟨D, x, y⟩

/-- **Enriched comparison beyond HTT Warning 1.2.3.3.** For every small simplicial
category the actual coherent nerve counit is a DK-equivalence. No horn-filling
claim about its nerve is needed. The necklace argument is due to @u9lyfish,
using @Yonoha's lift formalized by @Dharmavati213. -/
theorem coherentNerveCounit_isGeometricEquivalence_unrestricted :
    SimplicialFunctor.IsGeometricEquivalence (coherentRealizationAdjunction.counit.app D) := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory]
  refine ⟨fun a b ↦ Localization.inverts toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences _
    (coherentNerveCounit_geometricWeakEquivalence_unrestricted D a b), ⟨fun c ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := (coherentNerveVertexEquiv D).surjective c
  refine ⟨SimplicialComponents.of.{u} (vertex coherentRealization coherentRealizationObjectsIso x),
    ⟨eqToIso ?_⟩⟩
  rw [← hx, coherentNerveVertexEquiv_apply]
  rfl

end HigherToposTheory

namespace HigherToposTheory

open LeanFormalizations.Quasicategories RightMappingComparison

universe w

variable (D : Type w) [Category.{u} D] [SimplicialCategory D]

/-- Transport the comparison from the common ambient universe to the realization
of the original nerve. The first factor is induced by the nerve isomorphism. -/
theorem mixedCoherentNerveCounit_map_weakEquivalence_unrestricted
    (a b : coherentRealization.obj (SimplicialNerve D)) :
    simplicialGeometricWeakEquivalences ((mixedCoherentNerveCounit.{u, w} D).map a b) := by
  rw [mixedCoherentNerveCounit_map]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ ?_
    (coherentNerveCounit_geometricWeakEquivalence_unrestricted (mixedCoherentNerveAmbient D) _ _)
  let : IsIso ((coherentRealization.map (mixedCoherentNerveIso.{u, w} D).inv).map a b) :=
    EndpointChain.homMap_isIso (coherentRealization.mapIso (mixedCoherentNerveIso D).symm) a b
  exact simplicialGeometricWeakEquivalences.of_isIso _

/-- The comparison on the original objects, with their hom lifted to the universe
of the nerve, is a weak equivalence without a fibrancy assumption. -/
theorem mixedCoherentNerveCounitHom_weakEquivalence_unrestricted (a b : D) :
    simplicialGeometricWeakEquivalences (mixedCoherentNerveCounitHom.{u, w} D a b) := by
  unfold mixedCoherentNerveCounitHom
  exact homMap_weakEquivalence _ _ _
    (mixedCoherentNerveCounit_map_weakEquivalence_unrestricted D _ _)

/-- The enriched comparison for arbitrary simplicial categories, with independent
object and hom universes, using the Book's transported counit. -/
theorem mixedCoherentNerveCounit_isGeometricEquivalence_unrestricted :
    SimplicialFunctor.IsGeometricEquivalence (mixedCoherentNerveCounit.{u, w} D) := by
  rw [SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory]
  refine ⟨fun a b ↦ Localization.inverts toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences _
    (mixedCoherentNerveCounit_map_weakEquivalence_unrestricted D a b), ⟨fun c ↦ ?_⟩⟩
  let x := (simplicialNerveVertexEquiv D).symm (show mixedCoherentNerveAmbient D from c).down
  refine ⟨SimplicialComponents.of.{max u w} (vertex coherentRealization coherentRealizationObjectsIso x),
    ⟨eqToIso ?_⟩⟩
  change SimplicialComponents.of.{max u w} ((mixedCoherentNerveCounit D).obj
    (vertex coherentRealization coherentRealizationObjectsIso x)) = _
  rw [mixedCoherentNerveCounit_obj, Equiv.apply_symm_apply]
  rfl

end HigherToposTheory
