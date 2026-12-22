module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import Mathlib.Order.Zorn
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Raising injectively fibrant diagrams of Kan complexes

A large pointwise trivial cofibration out of a small diagram can be followed
by a pointwise Kan replacement. Choose relative deformation retractions
object by object. Subdiagrams closed under these homotopies and containing
the original diagram are still pointwise equivalent to it. Each simplex lies
in a small such subdiagram, and intersections are closed. This lets us
extend a partial retraction by the *small* injective lifting property.
-/

open CategoryTheory Limits HomotopicalAlgebra SSet Opposite MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

namespace HigherToposTheory.InjectiveLift

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {J : Type u} [SmallCategory J] {D : J ⥤ SSet.{u}}
  {X Y : J ⥤ SSet.{u+1}}

attribute [local instance] kanQuillenModelCategory

private def shrink (X : J ⥤ SSet.{u+1}) [∀ j, FunctorToTypes.Small.{u} (X.obj j)] :
    J ⥤ SSet.{u} where
  obj j := FunctorToTypes.shrink (X.obj j)
  map f := FunctorToTypes.shrinkMap (X.map f)
  map_id j := by
    apply fullyFaithfulSSetULift.{u,u+1}.map_injective
    apply (cancel_mono (simplicialShrinkLiftIso (X.obj j)).hom).mp
    rw [simplicialShrinkLiftIso, simplicialShrinkLiftIsoMax_naturality, X.map_id,
      SSet.uliftFunctor.{u+1,u}.map_id, Category.comp_id, Category.id_comp]
  map_comp {i j k} f g := by
    apply fullyFaithfulSSetULift.{u,u+1}.map_injective
    apply (cancel_mono (simplicialShrinkLiftIso (X.obj k)).hom).mp
    rw [simplicialShrinkLiftIso, simplicialShrinkLiftIsoMax_naturality, SSet.uliftFunctor.{u+1,u}.map_comp,
      Category.assoc, simplicialShrinkLiftIsoMax_naturality,
      simplicialShrinkLiftIsoMax_naturality_assoc, X.map_comp]

private def shrinkIso (X : J ⥤ SSet.{u+1}) [∀ j, FunctorToTypes.Small.{u} (X.obj j)] :
    shrink X ⋙ SSet.uliftFunctor.{u+1,u} ≅ X :=
  NatIso.ofComponents (fun j ↦ simplicialShrinkLiftIso (X.obj j))
    (fun f ↦ simplicialShrinkLiftIsoMax_naturality.{u,u+1} (X.map f))

private theorem extendSmall (hD : IsInjectivelyFibrant D)
    [∀ j, FunctorToTypes.Small.{u} (X.obj j)] [∀ j, FunctorToTypes.Small.{u} (Y.obj j)]
    (i : X ⟶ Y) (hi : ∀ j, Mono (i.app j) ∧ simplicialGeometricWeakEquivalences (i.app j))
    (a : X ⟶ D ⋙ SSet.uliftFunctor.{u+1,u}) : ∃ b : Y ⟶ D ⋙ SSet.uliftFunctor.{u+1,u}, i ≫ b = a := by
  let ff := fullyFaithfulSSetULift.{u,u+1}
  let down {P Q : J ⥤ SSet.{u}} (g : P ⋙ SSet.uliftFunctor.{u+1,u} ⟶ Q ⋙ SSet.uliftFunctor.{u+1,u}) : P ⟶ Q :=
    { app j := ff.preimage (g.app j)
      naturality j k f := by
        apply ff.map_injective
        rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage]
        exact g.naturality f }
  let i' := down ((shrinkIso X).hom ≫ i ≫ (shrinkIso Y).inv)
  let a' := down ((shrinkIso X).hom ≫ a)
  have ht (j : J) : Mono (i'.app j) ∧ simplicialGeometricWeakEquivalences (i'.app j) := by
    have he : SSet.uliftFunctor.{u+1,u}.map (i'.app j) =
        (shrinkIso X).hom.app j ≫ i.app j ≫ (shrinkIso Y).inv.app j :=
      ff.map_preimage _
    have hm : Mono (i.app j) := (hi j).1
    have hm' : Mono (SSet.uliftFunctor.{u+1,u}.map (i'.app j)) := by rw [he]; infer_instance
    refine ⟨?_, (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} _).1 ?_⟩
    · constructor
      intro Z f g h
      apply ff.map_injective
      apply (cancel_mono (SSet.uliftFunctor.{u+1,u}.map (i'.app j))).mp
      rw [← SSet.uliftFunctor.{u+1,u}.map_comp, ← SSet.uliftFunctor.{u+1,u}.map_comp, h]
    rw [he]
    exact (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk ((shrinkIso X).app j) ((shrinkIso Y).app j) (by simp))).2 (hi j).2
  let t := Functor.isTerminalConst J (terminalIsTerminal (C := SSet.{u}))
  have h : HasLiftingProperty i' (t.from D) := hD _
    ⟨fun j ↦ (cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff _).2 (ht j).1),
      fun j ↦ (ht j).2⟩
  have sq : CommSq a' i' (t.from D) (t.from _) := ⟨t.hom_ext _ _⟩
  let := h.sq_hasLift sq
  refine ⟨(shrinkIso Y).inv ≫ Functor.whiskerRight sq.lift SSet.uliftFunctor.{u+1,u}, ?_⟩
  apply NatTrans.ext; funext j
  have hh := congrArg SSet.uliftFunctor.{u+1,u}.map (NatTrans.congr_app sq.fac_left j)
  simp only [NatTrans.comp_app, Functor.map_comp, i', a', down, ff.map_preimage, Category.assoc] at hh
  exact (cancel_epi ((shrinkIso X).hom.app j)).mp hh

section
open scoped Simplicial

private structure Retraction (i : D ⋙ SSet.uliftFunctor.{u+1,u} ⟶ Y) where
  r (j : J) : Y.obj j ⟶ (D ⋙ SSet.uliftFunctor.{u+1,u}).obj j
  left (j : J) : i.app j ≫ r j = 𝟙 _
  H (j : J) : Y.obj j ⊗ Δ[1] ⟶ Y.obj j
  zero (j : J) : ι₀ ≫ H j = r j ≫ i.app j
  one (j : J) : ι₁ ≫ H j = 𝟙 _
  rel (j : J) : i.app j ▷ Δ[1] ≫ H j = SemiCartesianMonoidalCategory.fst _ _ ≫ i.app j

variable {i : D ⋙ SSet.uliftFunctor.{u+1,u} ⟶ Y} (R : Retraction i)

private structure Piece where
  mem (j : J) (d : SimplexCategoryᵒᵖ) : (Y.obj j).obj d → Prop
  base (j d x) : mem j d ((i.app j).app d x)
  face {j d e} (f : d ⟶ e) {y} : mem j d y → mem j e ((Y.obj j).map f y)
  arrow {j k} (f : j ⟶ k) {d y} : mem j d y → mem k d ((Y.map f).app d y)
  path {j d y} (t : (Δ[1] : SSet.{u+1}).obj d) : mem j d y → mem j d ((R.H j).app d (y,t))

variable {R}

private def Piece.diagram (P : Piece R) : J ⥤ SSet.{u+1} where
  obj j :=
    { obj d := {y // P.mem j d y}
      map f := ↾fun y ↦ ⟨_, P.face f y.2⟩
      map_id d := by
        apply ConcreteCategory.hom_ext
        intro y
        exact Subtype.ext (ConcreteCategory.congr_hom ((Y.obj j).map_id d) y.val)
      map_comp f g := by
        apply ConcreteCategory.hom_ext
        intro y
        exact Subtype.ext (ConcreteCategory.congr_hom ((Y.obj j).map_comp f g) y.val) }
  map f :=
    { app d := ↾fun y ↦ ⟨_, P.arrow f y.2⟩
      naturality d e g := by
        apply ConcreteCategory.hom_ext
        intro y
        have hh := ConcreteCategory.congr_hom ((Y.map f).naturality g) y.val
        exact Subtype.ext hh }
  map_id j := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_id j) d) y.val)
  map_comp f g := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp f g) d) y.val)

private def Piece.unit (P : Piece R) (j : J) : (D ⋙ SSet.uliftFunctor.{u+1,u}).obj j ⟶ P.diagram.obj j where
  app d := ↾fun x ↦ ⟨_, P.base j d x⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    have hh := ConcreteCategory.congr_hom ((i.app j).naturality f) x
    exact Subtype.ext hh

private theorem Piece.equiv (P : Piece R) (j : J) : WeakEquivalence (P.unit j) := by
  let r : P.diagram.obj j ⟶ (D ⋙ SSet.uliftFunctor.{u+1,u}).obj j :=
    { app d := ↾fun y ↦ (R.r j).app d y.val
      naturality d e f := by
        apply ConcreteCategory.hom_ext
        intro y
        exact ConcreteCategory.congr_hom ((R.r j).naturality f) y.val }
  let H : P.diagram.obj j ⊗ Δ[1] ⟶ P.diagram.obj j :=
    { app d := ↾fun t ↦ ⟨_, P.path t.2 t.1.2⟩
      naturality d e f := by
        apply ConcreteCategory.hom_ext
        intro t
        have hh := ConcreteCategory.congr_hom ((R.H j).naturality f) ⟨t.1.val,t.2⟩
        exact Subtype.ext hh }
  apply (weakEquivalence_iff _).2
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  refine hasSimplicialHomotopyInverse_of_strictRetraction _ r ?_ H ?_ ?_
  · ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (R.left j) d) x
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    have hh := ConcreteCategory.congr_hom (NatTrans.congr_app (R.zero j) d) y.val
    exact Subtype.ext hh
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    have hh := ConcreteCategory.congr_hom (NatTrans.congr_app (R.one j) d) y.val
    exact Subtype.ext hh

private def Piece.incl {P Q : Piece R} (h : ∀ j d y, P.mem j d y → Q.mem j d y) :
    P.diagram ⟶ Q.diagram where
  app j := { app d := ↾fun y ↦ ⟨y.val, h j d _ y.2⟩, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

private theorem Piece.trivial {P Q : Piece R} (h : ∀ j d y, P.mem j d y → Q.mem j d y) (j : J) :
    Mono ((Piece.incl h).app j) ∧ simplicialGeometricWeakEquivalences ((Piece.incl h).app j) := by
  constructor
  · have (d : SimplexCategoryᵒᵖ) : Mono (((Piece.incl h).app j).app d) :=
      (mono_iff_injective _).2 (fun _ _ he ↦ Subtype.ext (congrArg (fun x : {y // Q.mem j d y} ↦ x.val) he))
    exact NatTrans.mono_of_mono_app _
  · let := P.equiv j
    have : WeakEquivalence (P.unit j ≫ (Piece.incl h).app j) := Q.equiv j
    exact (weakEquivalence_iff _).1 (weakEquivalence_of_precomp (P.unit j) _)

end

variable {i : D ⋙ SSet.uliftFunctor.{u+1,u} ⟶ Y} {R : Retraction i}
/-- Terms generating the piece through a specified simplex. The homotopy
parameter is coded by a map of finite ordinals, in the smaller universe. -/
private inductive WordStep (D : J ⥤ SSet.{u}) (a : J) (b : SimplexCategoryᵒᵖ) :
  J → SimplexCategoryᵒᵖ → Type u where
  | startAt : (WordStep D a b a b)
  | base (j d) (x : (D.obj j).obj d) : (WordStep D a b j d)
  | face {j d e} (f : d ⟶ e) : (WordStep D a b j d → WordStep D a b j e)
  | arrow {j k d} (f : j ⟶ k) : (WordStep D a b j d → WordStep D a b k d)
  | path {j} {d : SimplexCategoryᵒᵖ} (t : d.unop ⟶ SimplexCategory.mk 1) :
      WordStep D a b j d → WordStep D a b j d

variable (R) {a : J} {b : SimplexCategoryᵒᵖ} (z : (Y.obj a).obj b)

private def eval :
    {j : J} → {d : SimplexCategoryᵒᵖ} → WordStep D a b j d → ((Y.obj j).obj d)
  | _, _, .startAt => z
  | _, _, .base j d x => (i.app j).app d (ULift.up x)
  | j, _, .face f t => (Y.obj j).map f (eval t)
  | _, d, .arrow f t => (Y.map f).app d (eval t)
  | j, d, .path s t => (R.H j).app d (eval t, stdSimplex.objEquiv.symm s)

private def generated : Piece R where
  mem j d y := y ∈ Set.range (eval R z (j := j) (d := d))
  base j d x := ⟨.base j d x.down, rfl⟩
  face f := by rintro _ ⟨t,rfl⟩; exact ⟨.face f t,rfl⟩
  arrow f := by rintro _ _ ⟨t,rfl⟩; exact ⟨.arrow f t,rfl⟩
  path s := by
    rintro ⟨t,rfl⟩
    refine ⟨.path (stdSimplex.objEquiv s) t, ?_⟩
    rw [eval, Equiv.symm_apply_apply]

private instance generated_small (j : J) : FunctorToTypes.Small.{u} ((generated R z).diagram.obj j) :=
  fun d ↦ small_of_surjective (f := Set.rangeFactorization (eval R z (j := j) (d := d)))
    Set.rangeFactorization_surjective

private abbrev Graph (_i : D ⋙ SSet.uliftFunctor.{u+1,u} ⟶ Y) :=
  ∀ j d, (Y.obj j).obj d → ((D ⋙ SSet.uliftFunctor.{u+1,u}).obj j).obj d → Prop

open scoped Simplicial

private structure Good (G : Graph i) : Prop where
  base (j d x) : G j d ((i.app j).app d x) x
  unique {j d y x x'} : G j d y x → G j d y x' → x = x'
  face {j d e} (f : d ⟶ e) {y x} : G j d y x →
    G j e ((Y.obj j).map f y) (((D ⋙ SSet.uliftFunctor.{u+1,u}).obj j).map f x)
  arrow {j k} (f : j ⟶ k) {d y x} : G j d y x →
    G k d ((Y.map f).app d y) (((D ⋙ SSet.uliftFunctor.{u+1,u}).map f).app d x)
  path {j d y x} (t : (Δ[1] : SSet.{u+1}).obj d) : G j d y x → ∃ w, G j d ((R.H j).app d (y,t)) w

private theorem maximal : ∃ G : Graph i, Maximal (Good R) G := by
  let B : Graph i := fun j d y x ↦ (i.app j).app d x = y
  have hB : Good R B := by
    constructor
    · exact fun _ _ _ ↦ rfl
    · intro j d y x x' h h'
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (R.left j) d) x
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (R.left j) d) x'
      exact h1.symm.trans ((congrArg ((R.r j).app d) (Eq.trans h (Eq.symm h'))).trans h2)
    · rintro j d e f _ x rfl
      exact ConcreteCategory.congr_hom ((i.app j).naturality f) x
    · rintro j k f d _ x rfl
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality f) d) x
    · rintro j d _ x t rfl
      exact ⟨x, (ConcreteCategory.congr_hom (NatTrans.congr_app (R.rel j) d) ⟨x,t⟩).symm⟩
  suffices ∃ m, B ≤ m ∧ Maximal (Good R) m from ⟨_, this.choose_spec.2⟩
  apply zorn_le_nonempty₀ {G | Good R G} _ B hB
  intro c hc ht V hV
  refine ⟨fun j d y x ↦ ∃ G ∈ c, G j d y x, ?_, fun G hG j d y x h ↦ ⟨G,hG,h⟩⟩
  constructor
  · exact fun j d x ↦ ⟨V,hV,(show Good R _ from hc hV).base j d x⟩
  · rintro j d y x x' ⟨G,hG,h⟩ ⟨F,hF,h'⟩
    rcases ht.total hG hF with e | e
    · exact (show Good R _ from hc hF).unique (e _ _ _ _ h) h'
    · exact (show Good R _ from hc hG).unique h (e _ _ _ _ h')
  · rintro j d e f y x ⟨G,hG,h⟩
    exact ⟨G,hG,(show Good R _ from hc hG).face f h⟩
  · rintro j k f d y x ⟨G,hG,h⟩
    exact ⟨G,hG,(show Good R _ from hc hG).arrow f h⟩
  · rintro j d y x t ⟨G,hG,h⟩
    obtain ⟨w,hw⟩ := (show Good R _ from hc hG).path t h
    exact ⟨w,G,hG,hw⟩

variable {R} {G : Graph i}

private def Good.dom (h : Good R G) : Piece R where
  mem j d y := ∃ x, G j d y x
  base j d x := ⟨_,h.base j d x⟩
  face f := fun {_} ⟨_,hx⟩ ↦ ⟨_,h.face f hx⟩
  arrow f := fun {_ _} ⟨_,hx⟩ ↦ ⟨_,h.arrow f hx⟩
  path t := fun ⟨_,hx⟩ ↦ h.path t hx

private def Good.restrict (h : Good R G) (P : Piece R)
    (s : ∀ j d y, P.mem j d y → h.dom.mem j d y) : P.diagram ⟶ D ⋙ SSet.uliftFunctor.{u+1,u} where
  app j :=
    { app d := ↾fun y ↦ (s j d y.val y.2).choose
      naturality d e f := by
        apply ConcreteCategory.hom_ext
        intro y
        exact h.unique (s j e _ (P.face f y.2)).choose_spec (h.face f (s j d _ y.2).choose_spec) }
  naturality j k f := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
    exact h.unique (s k d _ (P.arrow f y.2)).choose_spec (h.arrow f (s j d _ y.2).choose_spec)

private def meet (P Q : Piece R) : Piece R where
  mem j d y := P.mem j d y ∧ Q.mem j d y
  base j d x := ⟨P.base j d x,Q.base j d x⟩
  face f := fun {_} h ↦ ⟨P.face f h.1,Q.face f h.2⟩
  arrow f := fun {_ _} h ↦ ⟨P.arrow f h.1,Q.arrow f h.2⟩
  path t := fun h ↦ ⟨P.path t h.1,Q.path t h.2⟩

private theorem total (hD : IsInjectivelyFibrant D) (hm : Maximal (Good R) G) :
    ∃ x, G a b z x := by
  let P := generated R z
  have h := hm.prop
  let Q := meet h.dom P
  have (j : J) : FunctorToTypes.Small.{u} (Q.diagram.obj j) := fun d ↦
    small_of_injective (β := (P.diagram.obj j).obj d)
      (f := fun y : {y // Q.mem j d y} ↦ ⟨y.val,y.2.2⟩)
      (fun _ _ e ↦ Subtype.ext (congrArg (fun x : {y // P.mem j d y} ↦ x.val) e))
  let s : ∀ j d y, Q.mem j d y → h.dom.mem j d y := fun _ _ _ hy ↦ hy.1
  let t : ∀ j d y, Q.mem j d y → P.mem j d y := fun _ _ _ hy ↦ hy.2
  obtain ⟨g,hg⟩ := extendSmall hD (Piece.incl t) (Piece.trivial t) (h.restrict Q s)
  have agree {j d y x} (hx : G j d y x) (hy : P.mem j d y) :
      x = (g.app j).app d ⟨y,hy⟩ := by
    let q : Q.mem j d y := ⟨⟨x,hx⟩,hy⟩
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hg j) d) ⟨y,q⟩
    exact (h.unique hx (s j d y q).choose_spec).trans he.symm
  let F : Graph i := fun j d y x ↦ G j d y x ∨ ∃ hy : P.mem j d y, (g.app j).app d ⟨y,hy⟩ = x
  have hf : Good R F := by
    constructor
    · exact fun j d x ↦ .inl (h.base j d x)
    · rintro j d y x x' (hx | ⟨hy,rfl⟩) (hx' | ⟨hy',rfl⟩)
      · exact h.unique hx hx'
      · exact agree hx hy'
      · exact (agree hx' hy).symm
      · rfl
    · rintro j d e f y x (hx | ⟨hy,rfl⟩)
      · exact .inl (h.face f hx)
      · exact .inr ⟨P.face f hy, ConcreteCategory.congr_hom ((g.app j).naturality f) ⟨y,hy⟩⟩
    · rintro j k f d y x (hx | ⟨hy,rfl⟩)
      · exact .inl (h.arrow f hx)
      · exact .inr ⟨P.arrow f hy, ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) d) ⟨y,hy⟩⟩
    · rintro j d y x u (hx | ⟨hy,rfl⟩)
      · obtain ⟨w,hw⟩ := h.path u hx
        exact ⟨w,.inl hw⟩
      · exact ⟨_,.inr ⟨P.path u hy,rfl⟩⟩
  have le : F ≤ G := hm.le_of_ge hf (fun _ _ _ _ hx ↦ .inl hx)
  have hz : P.mem a b z := ⟨.startAt,rfl⟩
  exact ⟨_,le _ _ _ _ (.inr ⟨hz,rfl⟩)⟩

private theorem naturalRetraction (hD : IsInjectivelyFibrant D) (R : Retraction i) :
    ∃ r : Y ⟶ D ⋙ SSet.uliftFunctor.{u+1,u}, i ≫ r = 𝟙 _ := by
  obtain ⟨G, hm⟩ := maximal R
  have h := hm.prop
  have all (j d) (y : (Y.obj j).obj d) := total y hD hm
  let r : Y ⟶ D ⋙ SSet.uliftFunctor.{u+1,u} :=
    { app j :=
        { app d := ↾fun y ↦ (all j d y).choose
          naturality d e f := by
            apply ConcreteCategory.hom_ext
            intro y
            exact h.unique (all j e _).choose_spec (h.face f (all j d y).choose_spec) }
      naturality j k f := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
        exact h.unique (all k d _).choose_spec (h.arrow f (all j d y).choose_spec) }
  refine ⟨r, ?_⟩
  apply NatTrans.ext; funext j
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact h.unique (all j d _).choose_spec (h.base j d x)

private theorem retractKan (hD : IsInjectivelyFibrant D) (i : D ⋙ SSet.uliftFunctor.{u+1,u} ⟶ Y)
    (hi : ∀ j, anodyneExtensions (i.app j)) (hY : ∀ j, (Y.obj j).KanComplex) :
    ∃ r : Y ⟶ D ⋙ SSet.uliftFunctor.{u+1,u}, i ≫ r = 𝟙 _ := by
  have h (j : J) : ((D ⋙ SSet.uliftFunctor.{u+1,u}).obj j).KanComplex := by
    apply (kanComplex_ulift_iff (D.obj j)).2
    let t := Functor.isTerminalConst J (terminalIsTerminal (C := SSet.{u}))
    exact (isFibrant_iff_of_isTerminal ((t.from D).app j) terminalIsTerminal).2
      ((fibration_iff _).2 (injectiveFibrations_le_projectiveFibrations J _ _ hD j))
  choose r hr H h₀ h₁ rel using fun j ↦ exists_relativeDeformationRetraction_of_anodyne (i.app j) (hi j)
  exact naturalRetraction hD ⟨r,hr,H,h₀,h₁,rel⟩

/-- The larger lifting property holds even against diagrams whose values
are not small. Push out first, then make the codomain pointwise Kan. -/
public theorem fibrant (hD : IsInjectivelyFibrant D) :
    IsInjectivelyFibrant (D ⋙ SSet.uliftFunctor.{u+1,u}) := by
  intro A B f hf
  constructor
  intro a b _
  let W := SSet.modelCategoryQuillen.J.{u+1}
  let t := Functor.isTerminalConst J (terminalIsTerminal (C := SSet.{u+1}))
  let F := MorphismProperty.factorizationData (W.rlp.llp.functorCategory J)
    (W.rlp.functorCategory J) (t.from (pushout a f))
  have hk (j : J) : (F.Z.obj j).KanComplex :=
    (isFibrant_iff_of_isTerminal (F.p.app j) terminalIsTerminal).2
      ((SSet.modelCategoryQuillen.fibration_iff _).2 (F.hp j))
  have hi (j : J) : anodyneExtensions ((pushout.inl a f ≫ F.i).app j) := by
    have h : anodyneExtensions (f.app j) :=
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
        ⟨(modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 (hf.1 j)), hf.2 j⟩
    exact anodyneExtensions.comp_mem _ _ (MorphismProperty.of_isPushout
      ((IsPushout.of_hasPushout a f).map ((evaluation J _).obj j)) h) (F.hi j)
  obtain ⟨r,hr⟩ := retractKan hD _ hi hk
  refine ⟨⟨{ l := pushout.inr a f ≫ F.i ≫ r, fac_left := ?_, fac_right := t.hom_ext _ _ }⟩⟩
  rw [Category.assoc] at hr
  rw [← Category.assoc, ← pushout.condition, Category.assoc, hr, Category.comp_id]

/-- Transport the homotopy limit test, allowing a change of presentation of
the raised diagram. The compatibility is required at every original leg. -/
public theorem homotopyLimit {c : Cone D} (hc : IsHomotopyLimit c)
    (e : X ≅ D ⋙ SSet.uliftFunctor.{u+1,u}) (d : Cone X) (p : d.pt ≅ SSet.uliftFunctor.{u+1,u}.obj c.pt)
    (hp : ∀ j, d.π.app j ≫ e.hom.app j = p.hom ≫ SSet.uliftFunctor.{u+1,u}.map (c.π.app j)) :
    IsHomotopyLimit d := by
  obtain ⟨R, hR⟩ := hc
  let T : InjectiveFibrantReplacement X :=
    { diagram := R.diagram ⋙ SSet.uliftFunctor.{u+1,u}
      hom := e.hom ≫ Functor.whiskerRight R.hom SSet.uliftFunctor.{u+1,u}
      weakEquivalence j := by
        have : WeakEquivalence (SSet.uliftFunctor.{u+1,u}.map (R.hom.app j)) := (weakEquivalence_iff _).2
          ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} _).2 (R.weakEquivalence j))
        exact (weakEquivalence_iff _).1 (inferInstance : WeakEquivalence
          (e.hom.app j ≫ SSet.uliftFunctor.{u+1,u}.map (R.hom.app j)))
      fibrant := fibrant R.fibrant }
  have : PreservesLimitsOfShape J SSet.uliftFunctor.{u+1,u} := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  have eq : T.comparison d = p.hom ≫ SSet.uliftFunctor.{u+1,u}.map (R.comparison c) ≫
      (preservesLimitIso SSet.uliftFunctor.{u+1,u} R.diagram).hom := by
    apply limit.hom_ext
    intro j
    simp only [T, InjectiveFibrantReplacement.comparison, limit.lift_π, Cone.postcompose_obj_π,
      NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc, preservesLimitIso_hom_π,
      ← SSet.uliftFunctor.{u+1,u}.map_comp]
    rw [← Category.assoc, hp, Category.assoc, ← SSet.uliftFunctor.{u+1,u}.map_comp]
  refine ⟨T, ?_⟩
  rw [eq]
  have : WeakEquivalence (SSet.uliftFunctor.{u+1,u}.map (R.comparison c)) := (weakEquivalence_iff _).2
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} _).2
      ((weakEquivalence_iff _).1 hR))
  infer_instance

end

end HigherToposTheory.InjectiveLift
