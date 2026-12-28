module

public import HigherToposTheory.Chapter7.DisjointEtaleSchemeStages
public import HigherToposTheory.Chapter7.VerdierMarkedIndex
public import LeanFormalizations.Quasicategories.KanReplacement
import all HigherToposTheory.Chapter7.VerdierMarkedIndex
import all HigherToposTheory.Chapter7.HypercoverIndex

/-! The scheme-component diagram on the original ordinary hypercover index of
Hoyois §5, after sending degreewise components to the homotopy category of spaces. -/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.HypercoverIndex HigherToposTheory.VerdierClasses
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

private abbrev atChart (i : I) := op (smallAffineSummand K i)

set_option backward.isDefEq.respectTransparency false in
/-- An original presheaf family induces a family on the actual scheme components.
In each degree it acts on the given simplex and leaves its chart coordinate fixed. -/
def schemeComponentFamily {a b : OriginalHypercover K} {L : SSet.{u}}
    (h : presheafTensor a.obj.left L ⟶ b.obj.left) :
    (originalSchemeComponents K).obj a ⊗ L ⟶ (originalSchemeComponents K).obj b where
  app n := TypeCat.ofHom fun (z, t) ↦
    let x := (originalSchemeLabel K a n).symm z
    originalSchemeLabel K b n ⟨x.1, (h.app (atChart K x.1)).app n (x.2, t)⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨z, t⟩
    obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
    let D := originalSchemeComponents K
    let G (m : SimplexCategoryᵒᵖ) (t : L.obj m)
        (y : Σ i, ((originalSummandDiagram K i).obj a).obj m) :=
      originalSchemeLabel K b m ⟨y.1, (h.app (atChart K y.1)).app m (y.2, t)⟩
    change G m (L.map g t) ((originalSchemeLabel K a m).symm
        ((D.obj a).map g (originalSchemeLabel K a n ⟨i, x⟩))) =
      (D.obj b).map g (G n t ((originalSchemeLabel K a n).symm (originalSchemeLabel K a n ⟨i, x⟩)))
    dsimp only [G, D]
    rw [originalSchemeLabel_operator, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      originalSchemeLabel_operator]
    let xt : ((presheafTensor a.obj.left L).obj (atChart K i)).obj n := (x, t)
    have hnat := ConcreteCategory.congr_hom ((h.app (atChart K i)).naturality g) xt
    exact congrArg (fun y ↦ originalSchemeLabel K b m ⟨i, y⟩) hnat

theorem schemeComponentFamily_apply {a b : OriginalHypercover K} {L : SSet.{u}}
    (h : presheafTensor a.obj.left L ⟶ b.obj.left) (n : SimplexCategoryᵒᵖ)
    (i : I) (x : ((originalSummandDiagram K i).obj a).obj n) (t : L.obj n) :
    (schemeComponentFamily K h).app n (originalSchemeLabel K a n ⟨i, x⟩, t) =
      originalSchemeLabel K b n ⟨i, (h.app (op (smallAffineSummand K i))).app n (x, t)⟩ := by
  change (let y := (originalSchemeLabel K a n).symm (originalSchemeLabel K a n ⟨i, x⟩)
          originalSchemeLabel K b n ⟨y.1, (h.app (atChart K y.1)).app n (y.2, t)⟩) = _
  rw [Equiv.symm_apply_apply]

private theorem family_endpoint {a b : OriginalHypercover K} {L : SSet.{u}}
    (e : (Δ[0] : SSet.{u}) ⟶ L) (h : presheafTensor a.obj.left L ⟶ b.obj.left)
    (r : a ⟶ b)
    (hr : presheafTensorMapRight a.obj.left e ≫ h = presheafTensorFst a.obj.left Δ[0] ≫ r.hom.left)
    (v : L _⦋0⦌) (hv : SSet.const v = SSet.const (SSet.yonedaEquiv e) (X := (originalSchemeComponents K).obj a)) :
    CartesianMonoidalCategory.lift (𝟙 ((originalSchemeComponents K).obj a)) (SSet.const v) ≫
      schemeComponentFamily K h = (originalSchemeComponents K).map r := by
  rw [hv]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨⟨i, x⟩, rfl⟩ := (originalSchemeLabel K a n).surjective z
  let w : (Δ[0] : SSet.{u}).obj n := stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋0⦌ 0)
  have hw : (SSet.const (SSet.yonedaEquiv e) (X := (originalSchemeComponents K).obj a)).app n
      (originalSchemeLabel K a n ⟨i, x⟩) = e.app n w := by
    have he := (SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv e)
      (SimplexCategory.const n.unop ⦋0⦌ 0)).symm
    rw [Equiv.symm_apply_apply] at he
    exact he
  change (schemeComponentFamily K h).app n
      (originalSchemeLabel K a n ⟨i, x⟩, (SSet.const (SSet.yonedaEquiv e)).app n
        (originalSchemeLabel K a n ⟨i, x⟩)) = _
  rw [hw, schemeComponentFamily_apply, originalSchemeLabel_refinement]
  have he := NatTrans.congr_app (NatTrans.congr_app hr (atChart K i)) n
  have hh := ConcreteCategory.congr_hom he
    (show ((presheafTensor a.obj.left Δ[0]).obj (atChart K i)).obj n from (x, w))
  exact congrArg (fun y ↦ originalSchemeLabel K b n ⟨i, y⟩) hh

/-- The original edge in the fixed augmentation Hom gives a simplicial homotopy
of the original maps on the degreewise scheme components. -/
def originalSchemeHomotopy {a b : OriginalHypercover K}
    {r s : a ⟶ b} (e : Edge (vertexEquiv a b r) (vertexEquiv a b s)) :
    SSet.Homotopy ((originalSchemeComponents K).map r) ((originalSchemeComponents K).map s) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let h := (familyEquiv a b Δ[1] f).val
  have endpoint (j : Fin 2) (t : a ⟶ b) (ht : (a ⟶[SSet.{u}] b).δ j e.edge = vertexEquiv a b t) :
      presheafTensorMapRight a.obj.left (stdSimplex.δ j) ≫ h =
        presheafTensorFst a.obj.left Δ[0] ≫ t.hom.left := by
    have he : stdSimplex.δ j ≫ f = SSet.yonedaEquiv.symm (vertexEquiv a b t) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ht
    rw [← familyEquiv_parameter, he, familyEquiv_vertex]
  refine { h := schemeComponentFamily K h, h₀ := ?_, h₁ := ?_, rel := ?_ }
  · exact family_endpoint K (stdSimplex.δ 1) h r (endpoint 1 r e.src_eq) _ rfl
  · exact family_endpoint K (stdSimplex.δ 0) h s (endpoint 0 s e.tgt_eq) _ rfl
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, hx⟩, t⟩
    exact hx.elim

theorem schemeClass_eq_of_edge {a b : OriginalHypercover K}
    {r s : a ⟶ b} (e : Edge (vertexEquiv a b r) (vertexEquiv a b s)) :
    toKanHomotopyCategory.map ((originalSchemeComponents K).map r) =
      toKanHomotopyCategory.map ((originalSchemeComponents K).map s) :=
  map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun {_ _} _ hi ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi) (originalSchemeHomotopy K e)

/-- Send an original component class to the class of the induced scheme map. -/
def schemeClassMap {a b : OriginalHypercover K} (c : of.{u} a ⟶ of.{u} b) :
    toKanHomotopyCategory.obj ((originalSchemeComponents K).obj a) ⟶
      toKanHomotopyCategory.obj ((originalSchemeComponents K).obj b) :=
  π₀.lift (fun v ↦ toKanHomotopyCategory.map ((originalSchemeComponents K).map ((vertexEquiv a b).symm v)))
    (fun v w e ↦ schemeClass_eq_of_edge K (r := (vertexEquiv a b).symm v)
      (s := (vertexEquiv a b).symm w) (e.ofEq (Equiv.apply_symm_apply _ _).symm
        (Equiv.apply_symm_apply _ _).symm)) c

private theorem schemeClassMap_componentMap {a b : OriginalHypercover K} (r : a ⟶ b) :
    schemeClassMap K (componentMap r) = toKanHomotopyCategory.map ((originalSchemeComponents K).map r) := by
  change toKanHomotopyCategory.map
    ((originalSchemeComponents K).map ((vertexEquiv a b).symm (vertexEquiv a b r))) = _
  rw [Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The classical diagram on the original ordinary component index of affine hypercovers. -/
@[expose] def classicalSchemeComponentDiagram : ComponentCategory.{u} (OriginalHypercover K) ⥤
    KanHomotopyCategory.{u} where
  obj a := toKanHomotopyCategory.obj ((originalSchemeComponents K).obj a)
  map := schemeClassMap K
  map_id a := by
    let x : OriginalHypercover K := a
    change schemeClassMap K (𝟙 (of.{u} x)) =
      𝟙 (toKanHomotopyCategory.obj ((originalSchemeComponents K).obj x))
    rw [← componentMap_id x, schemeClassMap_componentMap, (originalSchemeComponents K).map_id,
      toKanHomotopyCategory.map_id]
  map_comp {a b c} f g := by
    let x : OriginalHypercover K := a
    let y : OriginalHypercover K := b
    let z : OriginalHypercover K := c
    show schemeClassMap K (f ≫ g : of.{u} x ⟶ of.{u} z) = schemeClassMap K f ≫ schemeClassMap K g
    obtain ⟨r, rfl⟩ := componentMap_surjective x y f
    obtain ⟨s, rfl⟩ := componentMap_surjective y z g
    rw [← componentMap_comp, schemeClassMap_componentMap, schemeClassMap_componentMap,
      schemeClassMap_componentMap, Functor.map_comp, Functor.map_comp]

/-- The class of a strict refinement is represented by its actual scheme-component map. -/
theorem classicalSchemeComponentDiagram_refinement {a b : OriginalHypercover K} (r : a ⟶ b) :
    (classicalSchemeComponentDiagram K).map (componentMap r) =
      toKanHomotopyCategory.map ((originalSchemeComponents K).map r) := by
  exact schemeClassMap_componentMap K r

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
