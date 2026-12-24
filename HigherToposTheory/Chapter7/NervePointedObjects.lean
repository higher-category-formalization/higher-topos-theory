module

public import HigherToposTheory.Chapter7.PointedObjects
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter6.InverseImageFunctors
import all HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter6.OrdinarySimplicialObjects

/-!
# Pointed objects of the nerve of an ordinary category

For an ordinary category `D`, the ∞-category `N(D)_*` of pointed objects
([HTT Definition 7.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742), April 9, 2017)
is the nerve of the ordinary category of pointed objects of `D`.

* `PointedObjectCategory D` is the full subcategory of `Arrow D` on the arrows `1 ⟶ X` whose source
  is final, and `PointedObjectCategory.forget D` takes `1 ⟶ X` to `X`.
* `nervePointedObjectsIso D : N(PointedObjectCategory D) ≅ N(D)_*` is compatible with the functors
  to `N(D)` (`nervePointedObjectsIso_hom_target`).

This is the case `n = 0` of the proof of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) for the
category `D` of discrete objects of an ∞-topos.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe v u

namespace HigherToposTheory

noncomputable section

/-! ### The ordinary category of pointed objects -/

/-- The category of pointed objects of an ordinary category `D`: the full subcategory of `Arrow D`
on the arrows `1 ⟶ X` whose source is a final object. -/
abbrev PointedObjectCategory (D : Type u) [Category.{v} D] :=
  ObjectProperty.FullSubcategory (C := Arrow D) fun f ↦ Nonempty (IsTerminal f.left)

/-- The functor which takes a pointed object `1 ⟶ X` to `X`. -/
abbrev PointedObjectCategory.forget (D : Type u) [Category.{v} D] : PointedObjectCategory D ⥤ D :=
  ObjectProperty.ι _ ⋙ Arrow.rightFunc

/-! ### Arrows in the nerve -/

variable (D : Type u) [SmallCategory D]

private abbrev Two : Type u := ULift.{u} (Fin 2)

private def twoHom : (⟨0⟩ : Two.{u}) ⟶ ⟨1⟩ := homOfLE (ULift.up_le.2 (Fin.zero_le 1))

private def twoDown : Two.{u} ⥤ Fin 2 := (ULift.orderIso (α := Fin 2)).monotone.functor

private def arrowToDiagram : Arrow D ⥤ Two.{u} ⥤ D where
  obj f := twoDown ⋙ ComposableArrows.mk₁ f.hom
  map α := Functor.whiskerLeft twoDown (ComposableArrows.homMk₁ α.left α.right α.w.symm)
  map_id _ := by ext ⟨i⟩; fin_cases i <;> rfl
  map_comp _ _ := by ext ⟨i⟩; fin_cases i <;> rfl

private def diagramToArrow : (Two.{u} ⥤ D) ⥤ Arrow D where
  obj F := Arrow.mk (F.map twoHom)
  map α := Arrow.homMk (α.app ⟨0⟩) (α.app ⟨1⟩) (α.naturality twoHom).symm

private theorem arrowToDiagram_comp : arrowToDiagram D ⋙ diagramToArrow D = 𝟭 _ := rfl

private theorem diagram_ext {F G : Two.{u} ⥤ D} (h₀ : F.obj ⟨0⟩ = G.obj ⟨0⟩)
    (h₁ : F.obj ⟨1⟩ = G.obj ⟨1⟩)
    (h : F.map twoHom = eqToHom h₀ ≫ G.map twoHom ≫ eqToHom h₁.symm) : F = G := by
  have hobj (i : Two.{u}) : F.obj i = G.obj i := by
    obtain ⟨i⟩ := i
    match i with
    | 0 => exact h₀
    | 1 => exact h₁
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨i⟩ ⟨j⟩ f
  match i, j, f with
  | 0, 0, f => obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp
  | 1, 1, f => obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp
  | 0, 1, f => obtain rfl : f = twoHom := Subsingleton.elim _ _; exact h
  | 1, 0, f => exact absurd (show (1 : Fin 2) ≤ 0 from ULift.up_le.{0, u}.1 (leOfHom f)) (by decide)

private theorem diagramToArrow_comp : diagramToArrow D ⋙ arrowToDiagram D = 𝟭 _ := by
  have hobj (F : Two.{u} ⥤ D) : (arrowToDiagram D).obj ((diagramToArrow D).obj F) = F := by
    exact diagram_ext D rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine CategoryTheory.Functor.ext hobj fun F G α ↦ ?_
  apply NatTrans.ext
  funext ⟨i⟩
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  match i with
  | 0 => exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | 1 => exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private def arrowDiagramNerveIso : nerve (Arrow D) ≅ nerve (Two.{u} ⥤ D) where
  hom := nerveMap (arrowToDiagram D)
  inv := nerveMap (diagramToArrow D)
  hom_inv_id := congrArg nerveMap (arrowToDiagram_comp D)
  inv_hom_id := congrArg nerveMap (diagramToArrow_comp D)

private def preIso {J K : SSet.{u}} (e : J ≅ K) (X : SSet.{u}) :
    (ihom K).obj X ≅ (ihom J).obj X where
  hom := (MonoidalClosed.pre e.hom).app X
  inv := (MonoidalClosed.pre e.inv).app X
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id]
    rfl
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id]
    rfl

/-- The nerve of the arrow category of `D` is the arrow ∞-category of the nerve of `D`. -/
def nerveArrowCategoryIso : nerve (Arrow D) ≅ (ihom (Δ[1] : SSet.{u})).obj (nerve D) :=
  arrowDiagramNerveIso D ≪≫ nerveFunctorCategoryIso Two.{u} D ≪≫
    preIso (stdSimplex.isoNerve.{u} 1) (nerve D)

private theorem pre_comp_evalAtVertex {J K X : SSet.{u}} (i : J ⟶ K) (t : J _⦋0⦌) :
    (MonoidalClosed.pre i).app X ≫ evalAtVertex t X = evalAtVertex (i.app (op ⦋0⦌) t) X := by
  rw [comp_evalAtVertex, MonoidalClosed.uncurry_pre, lift_whiskerRight_assoc, SSet.const_comp]
  rfl

private theorem nerveFunctorCategoryComparison_evalAtVertex (A : Type u) [SmallCategory A]
    (a : (nerve A) _⦋0⦌) :
    nerveFunctorCategoryComparison A D ≫ evalAtVertex a (nerve D) =
      nerveMap ((evaluation A D).obj (nerveEquiv a)) := by
  rw [comp_evalAtVertex, uncurry_nerveFunctorCategoryComparison]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine (congrArg ((nerveMap (ordinaryDiagramEvaluation A D)).app d)
    (nerveProdComparison_app _ _ d _)).trans ?_
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j f ↦ ?_)
  let t := (SimplexCategory.toCat.map (d.unop.const ⦋0⦌ 0)).toFunctor
  let a' : Fin 1 ⥤ A := a
  have ht : a'.map (t.map f) = 𝟙 _ := by
    have h : t.map f = 𝟙 (t.obj i) := by
      change (show (0 : Fin 1) ⟶ 0 from t.map f) = 𝟙 (0 : Fin 1)
      exact Subsingleton.elim _ _
    rw [h]
    exact a'.map_id _
  change (x.obj i).map (a'.map (t.map f)) ≫ (x.map f).app _ = 𝟙 _ ≫ (x.map f).app _ ≫ 𝟙 _
  rw [ht, Category.comp_id]
  exact congrArg (· ≫ (x.map f).app _) ((x.obj i).map_id _)

private theorem nerveArrowCategoryIso_hom_evalAtVertex (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (nerveArrowCategoryIso D).hom ≫ evalAtVertex t (nerve D) =
      nerveMap (arrowToDiagram D ⋙ (evaluation Two.{u} D).obj
        (nerveEquiv ((stdSimplex.isoNerve.{u} 1).hom.app (op ⦋0⦌) t))) := by
  rw [nerveArrowCategoryIso, Iso.trans_hom, Iso.trans_hom, nerveFunctorCategoryIso_hom,
    Category.assoc, Category.assoc, preIso, pre_comp_evalAtVertex,
    nerveFunctorCategoryComparison_evalAtVertex]
  rfl

/-- Under `nerveArrowCategoryIso`, the evaluation at the source is the nerve of the source
functor. -/
theorem nerveArrowCategoryIso_hom_source :
    (nerveArrowCategoryIso D).hom ≫ arrowEndpoint (nerve D) 0 = nerveMap Arrow.leftFunc := by
  rw [arrowEndpoint_eq_evalAtVertex, nerveArrowCategoryIso_hom_evalAtVertex]
  exact congrArg nerveMap (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    fun _ _ _ ↦ ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Under `nerveArrowCategoryIso`, the evaluation at the target is the nerve of the target
functor. -/
theorem nerveArrowCategoryIso_hom_target :
    (nerveArrowCategoryIso D).hom ≫ arrowEndpoint (nerve D) 1 = nerveMap Arrow.rightFunc := by
  rw [arrowEndpoint_eq_evalAtVertex, nerveArrowCategoryIso_hom_evalAtVertex]
  exact congrArg nerveMap (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    fun _ _ _ ↦ ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-! ### Pointed objects of the nerve -/

variable {D} in
private theorem app_mem_pointedObjects_iff
    {e : nerve (Arrow D) ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve D)}
    (he : e ≫ arrowEndpoint (nerve D) 0 = nerveMap Arrow.leftFunc) {n : ℕ}
    (x : (nerve (Arrow D)) _⦋n⦌) :
    e.app (op ⦋n⦌) x ∈ (pointedObjects (nerve D)).obj (op ⦋n⦌) ↔
      ∀ i, Nonempty (IsTerminal (x.obj i).left) := by
  rw [pointedObjects_eq_fullSubcategory, mem_fullSubcategory_obj]
  have h (v : ⦋0⦌ ⟶ ⦋n⦌) : (arrowEndpoint (nerve D) 0).app (op ⦋0⦌)
      (((ihom (Δ[1] : SSet.{u})).obj (nerve D)).map v.op (e.app (op ⦋n⦌) x)) =
        nerveEquiv.symm (x.obj (v.toOrderHom 0)).left := by
    have h₁ : ((ihom (Δ[1] : SSet.{u})).obj (nerve D)).map v.op (e.app (op ⦋n⦌) x) =
        e.app (op ⦋0⦌) ((nerve (Arrow D)).map v.op x) :=
      (ConcreteCategory.congr_hom (e.naturality v.op) x).symm
    rw [h₁]
    refine (ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) _).trans ?_
    exact ComposableArrows.ext₀ rfl
  have h' (v : ⦋0⦌ ⟶ ⦋n⦌) := (stronglyFinal_iff_isFinal (HomotopyCategory.mk
      ((arrowEndpoint (nerve D) 0).app (op ⦋0⦌) (((ihom (Δ[1] : SSet.{u})).obj (nerve D)).map v.op
        (e.app (op ⦋n⦌) x))))).trans
    ((iff_of_eq (congrArg (IsFinal (nerve D)) (h v))).trans
      (isFinal_nerve_iff_nonempty_isTerminal _))
  exact ⟨fun H i ↦ (h' (SimplexCategory.const _ _ i)).1 (H _), fun H v ↦ (h' v).2 (H _)⟩

/-- The functor `N(D_*) ⟶ N(D)_*`. -/
private def nervePointedObjectsHom :
    nerve (PointedObjectCategory D) ⟶ (pointedObjects (nerve D) : SSet.{u}) :=
  Subcomplex.lift (nerveMap (ObjectProperty.ι _) ≫ (nerveArrowCategoryIso D).hom) <| by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    exact (app_mem_pointedObjects_iff (nerveArrowCategoryIso_hom_source D) _).2
      fun i ↦ (x.obj i).property

private instance : IsIso (nervePointedObjectsHom D) := by
  have h : ∀ n, IsIso ((nervePointedObjectsHom D).app n) := by
    rintro ⟨⟨n⟩⟩
    have hb := (CategoryTheory.isIso_iff_bijective _).1
      (inferInstance : IsIso ((nerveArrowCategoryIso D).hom.app (op ⦋n⦌)))
    refine (CategoryTheory.isIso_iff_bijective _).2 ⟨fun F F' h ↦ ?_, fun y ↦ ?_⟩
    · have h' : F ⋙ ObjectProperty.ι _ = F' ⋙ ObjectProperty.ι _ := hb.1 (congrArg Subtype.val h)
      have key {K K' : Fin (n + 1) ⥤ Arrow D} (hK : ∀ i, Nonempty (IsTerminal (K.obj i).left))
          (hK' : ∀ i, Nonempty (IsTerminal (K'.obj i).left)) (e : K = K') :
          ObjectProperty.lift (fun f : Arrow D ↦ Nonempty (IsTerminal f.left)) K hK =
            ObjectProperty.lift _ K' hK' := by
        subst e
        rfl
      exact key (fun i ↦ (F.obj i).property) (fun i ↦ (F'.obj i).property) h'
    · obtain ⟨x, hx⟩ := hb.2 y.1
      exact ⟨ObjectProperty.lift _ x
        ((app_mem_pointedObjects_iff (nerveArrowCategoryIso_hom_source D) x).1 (hx ▸ y.2)),
        Subtype.ext hx⟩
  exact NatIso.isIso_of_isIso_app _

/-- The ∞-category of pointed objects of `N(D)` is the nerve of the ordinary category of pointed
objects of `D`. -/
def nervePointedObjectsIso :
    nerve (PointedObjectCategory D) ≅ (pointedObjects (nerve D) : SSet.{u}) :=
  asIso (nervePointedObjectsHom D)

/-- The underlying arrow of a pointed object is unchanged by `nervePointedObjectsIso`. -/
@[reassoc]
theorem nervePointedObjectsIso_hom_ι :
    (nervePointedObjectsIso D).hom ≫ (pointedObjects (nerve D)).ι =
      nerveMap (ObjectProperty.ι _) ≫ (nerveArrowCategoryIso D).hom := by
  change nervePointedObjectsHom D ≫ _ = _
  rw [nervePointedObjectsHom, Subcomplex.lift_ι]

/-- `nervePointedObjectsIso` is compatible with the functors `(1 ⟶ X) ↦ X`. -/
@[reassoc]
theorem nervePointedObjectsIso_hom_target :
    (nervePointedObjectsIso D).hom ≫ pointedObjectsTarget (nerve D) =
      nerveMap (PointedObjectCategory.forget D) := by
  rw [pointedObjectsTarget, nervePointedObjectsIso_hom_ι_assoc, nerveArrowCategoryIso_hom_target]
  rfl

end

end HigherToposTheory
