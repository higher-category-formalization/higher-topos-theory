module

public import HigherToposTheory.Chapter6.FiniteLimitCompletion
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter6.FiniteLimitCompletion

/-!
# Ingredients toward cotensors of presheaf ∞-topoi

This module collects ingredients toward the presheaf case of
[HTT Proposition 6.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632)
(April 9, 2017, printed p. 614). That case says that, for a small ∞-category `D` with finite
limits and a small ∞-category `C`, the ∞-topos `X = 𝒫(D)` admits a cotensor `Mor(C, X)` in
the ∞-category of ∞-topoi. The printed proof takes `Mor(C, X) = 𝒫(D')`, where `D'` is
obtained from `Cᵒᵖ × D` by HTT Lemma 6.3.4.2 by freely adding finite limits while keeping
the finite limits of each `{c} × D`.

**Scope.** Nothing here proves `IsToposCotensor` or `ToposCotensorStatement`, and
Proposition 6.3.4.9 stays open. The module only supplies preparatory lemmas for that proof.
Lemma 6.3.4.2 enters only as the explicit hypothesis `SmallColimitCompletionStatement`.

- `exists_ambientLevelwiseLexCompletion`: the levelwise left exact completion of
  `D × Cᵒᵖ`, stated in the ambient universe of the ∞-topoi.
- `curryFullIso`: currying identifies the functors `A × K ⟶ Y` satisfying a property
  levelwise with the functors from `K` into the corresponding full subcategory of
  `Fun(A, Y)`.
- `areHomotopic_pre_app`: homotopy invariance of restriction.
- `algebraicPrecomposition_restrict`: restricting `algebraicPrecomposition` along a functor
  and uncurrying is restriction along the uncurried family.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.AdjointFunctorCategories
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HigherToposTheory

namespace PresheafToposCotensors

noncomputable section

open FiniteLimitCompletion

/-! ### The universe bridge -/

/-- The two universe lifts `SSet.{u} ⥤ SSet.{max (u + 1) v}` agree:
`ambientSmall X = U_v (U_{u+1} X) ≅ IndAmbient.lift X`. -/
def ambientLiftIso (X : SSet.{u}) :
    ambientSmall.{u, v} X ≅ IndAmbient.lift.{u, max (u + 1) v}.obj X :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up x.down.down
      invFun := fun x ↦ ULift.up (ULift.up x.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- `ambientSmall D × (ambientSmall C)ᵒᵖ ≅ IndAmbient.lift (Cᵒᵖ × D)`. -/
def ambientProdIso (C D : SSet.{u}) :
    ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ≅
      IndAmbient.lift.{u, max (u + 1) v}.obj (C.op ⊗ D) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up (SSet.opObjEquiv.symm (SSet.opObjEquiv x.2).down.down, x.1.down.down)
      invFun := fun x ↦ (ULift.up (ULift.up x.down.2),
        SSet.opObjEquiv.symm (ULift.up (ULift.up (SSet.opObjEquiv x.down.1))))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- The section `d ↦ (d, k)` of the projection `D × K ⟶ D` at a vertex `k`. -/
def sectionRight {D K : SSet.{u}} (k : K _⦋0⦌) : D ⟶ D ⊗ K :=
  lift (𝟙 D) (SSet.const k)

set_option linter.checkUnivs false in
set_option backward.isDefEq.respectTransparency false in
/-- **Levelwise left exact completion in the ambient universe.** The instance of HTT
Lemma 6.3.4.2 used in the proof of HTT Proposition 6.3.4.9, stated for the lifts
`ambientSmall` of small quasicategories into the universe of the ∞-topoi. For small
quasicategories `C` and `D`, with `D` admitting finite limits, there are a small
quasicategory `D'` with finite limits and `e₀ : D × Cᵒᵖ ⟶ D'`, left exact in the first
variable, such that for every quasicategory `Y` with finite limits restriction along `e₀`
from the left exact functors `D' ⟶ Y` to `Fun(D × Cᵒᵖ, Y)` is fully faithful with
essential image the functors that are left exact in the first variable. -/
theorem exists_ambientLevelwiseLexCompletion
    (h : SmallColimitCompletionStatement.{u, max (u + 1) v})
    (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (hD : AdmitsFiniteColimits D.op) :
    ∃ (D' : SSet.{u}) (_ : D'.Quasicategory)
      (e₀ : ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ⟶ ambientSmall.{u, v} D'),
      AdmitsFiniteColimits D'.op ∧
      (∀ k : (ambientSmall.{u, v} C).op _⦋0⦌, IsLeftExact (sectionRight k ≫ e₀)) ∧
      ∀ (Y : SSet.{max (u + 1) v}) [Y.Quasicategory], AdmitsFiniteColimits Y.op →
        SimplicialMap.IsFullyFaithful ((leftExactFunctionSpace (ambientSmall.{u, v} D') Y).ι ≫
          (pre e₀).app Y) ∧
        ∀ f : ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ⟶ Y,
          (mapHomotopyCategory ((leftExactFunctionSpace (ambientSmall.{u, v} D') Y).ι ≫
              (pre e₀).app Y)).essImage
              (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y f)) ↔
            ∀ k : (ambientSmall.{u, v} C).op _⦋0⦌, IsLeftExact (sectionRight k ≫ f) := by
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨D', _, e, hD', -, huniv⟩ := exists_levelwiseLexCompletion h C.op D hD
  let L := IndAmbient.lift.{u, max (u + 1) v}
  let α := ambientProdIso.{u, v} C D
  let β := ambientLiftIso.{u, v} D'
  let e₀ := α.hom ≫ L.map e ≫ β.inv
  have hcomm : e₀ ≫ β.hom = α.hom ≫ L.map e := by
    simp only [e₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let : (L.obj D').Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D').2 inferInstance
  let : (ambientSmall.{u, v} D').Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D').2 inferInstance)
  let : (ambientSmall.{u, v} D).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D).2 inferInstance)
  let : (L.obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  have key : ∀ (Y : SSet.{max (u + 1) v}) [Y.Quasicategory], AdmitsFiniteColimits Y.op →
      SimplicialMap.IsFullyFaithful ((leftExactFunctionSpace (ambientSmall.{u, v} D') Y).ι ≫
        (pre e₀).app Y) ∧
      ∀ f : ambientSmall.{u, v} D ⊗ (ambientSmall.{u, v} C).op ⟶ Y,
        (mapHomotopyCategory ((leftExactFunctionSpace (ambientSmall.{u, v} D') Y).ι ≫
            (pre e₀).app Y)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y f)) ↔
          ∀ k : (ambientSmall.{u, v} C).op _⦋0⦌, IsLeftExact (sectionRight k ≫ f) := by
    intro Y _ hY
    obtain ⟨hFF₀, hES₀⟩ := huniv Y hY
    have hmem : ∀ g : L.obj D' ⟶ Y,
        IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y g)))) ↔
        IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv
          (HomotopyCategory.mk (functionSpaceVertexEquiv _ Y (β.hom ≫ g))))) := by
      intro g
      simp only [HomotopyCategory.objEquiv]
      exact (isLeftExact_iso_comp_iff β g).symm
    obtain ⟨hFF, hES⟩ := restriction_iso_transport (L.map e) e₀ α β hcomm
      (fun v ↦ IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv v)))
      (fun v ↦ IsLeftExact ((functionSpaceVertexEquiv _ Y).symm (HomotopyCategory.objEquiv v)))
      hmem hFF₀
    refine ⟨hFF, fun f ↦ (hES f).trans ((hES₀ _).trans ?_)⟩
    constructor
    · intro hk k
      have hsec : L.map (section_ (SSet.opObjEquiv.symm (SSet.opObjEquiv k).down.down)) ≫ α.inv =
          (ambientLiftIso.{u, v} D).inv ≫ sectionRight k := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
      have := hk (SSet.opObjEquiv.symm (SSet.opObjEquiv k).down.down)
      rw [← Category.assoc, hsec, Category.assoc] at this
      exact (isLeftExact_iso_comp_iff (ambientLiftIso.{u, v} D).symm _).1 this
    · intro hk k
      let k' : (ambientSmall.{u, v} C).op _⦋0⦌ :=
        SSet.opObjEquiv.symm (ULift.up (ULift.up (SSet.opObjEquiv k)))
      have hsec : L.map (section_ k) ≫ α.inv =
          (ambientLiftIso.{u, v} D).inv ≫ sectionRight k' := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [← Category.assoc, hsec, Category.assoc]
      exact (isLeftExact_iso_comp_iff (ambientLiftIso.{u, v} D).symm _).2 (hk k')
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D').Quasicategory :=
    (quasicategory_ulift_iff D').2 inferInstance
  have hD'' : AdmitsFiniteColimits (ambientSmall.{u, v} D').op :=
    admitsFiniteColimits_op_ulift (admitsFiniteColimits_op_ulift hD')
  refine ⟨D', inferInstance, e₀, hD', ?_, key⟩
  -- each `e₀ (-, k)` is left exact: test the identity of `ambientSmall D'`
  intro k
  let Y := ambientSmall.{u, v} D'
  obtain ⟨-, hES⟩ := key Y hD''
  have hmemId : functionSpaceVertexEquiv Y Y (𝟙 Y) ∈
      (leftExactFunctionSpace Y Y).obj (op ⦋0⦌) := by
    have hP : IsLeftExact ((functionSpaceVertexEquiv Y Y).symm (HomotopyCategory.objEquiv
        (HomotopyCategory.mk (functionSpaceVertexEquiv Y Y (𝟙 Y))))) := by
      change IsLeftExact ((functionSpaceVertexEquiv Y Y).symm (functionSpaceVertexEquiv Y Y (𝟙 Y)))
      rw [Equiv.symm_apply_apply]
      exact isLeftExact_id Y
    exact (mem_fullSubcategory_obj_zero (fun v ↦ IsLeftExact
      ((functionSpaceVertexEquiv Y Y).symm (HomotopyCategory.objEquiv v))) _).2 hP
  have hres : ((leftExactFunctionSpace Y Y).ι ≫ (pre e₀).app Y).app (op ⦋0⦌)
      ⟨_, hmemId⟩ = functionSpaceVertexEquiv _ Y e₀ := by
    change ((pre e₀).app Y).app (op ⦋0⦌) (functionSpaceVertexEquiv Y Y (𝟙 Y)) = _
    rw [functionSpaceVertexEquiv_pre, Category.comp_id]
  exact (hES e₀).1 ⟨HomotopyCategory.mk ⟨_, hmemId⟩,
    ⟨eqToIso (congrArg HomotopyCategory.mk hres)⟩⟩ k

/-! ### Currying and vertices of function spaces -/

/-- `curry'` intertwines currying with the internal currying map. -/
theorem curry'_ihomCurry {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y) :
    curry' f ≫ ihomCurry A K Y = curry' (curry f) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left]
  simp only [curry', uncurry_curry]
  rw [uncurry_uncurry_ihomCurry, associator_inv_naturality_right_assoc,
    whiskerLeft_curry_ihom_ev_app, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

/-- The internal currying map sends the vertex of `f` to the vertex of `curry f`. -/
theorem functionSpaceVertexEquiv_curry {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y) :
    (ihomCurry A K Y).app (op ⦋0⦌) (functionSpaceVertexEquiv (A ⊗ K) Y f) =
      functionSpaceVertexEquiv K ((ihom A).obj Y) (curry f) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, ← yonedaEquiv_comp, Category.assoc, curry'_ihomCurry]

/-- The value of `curry f` at a vertex `k` is the vertex of the section `f(-, k)`. -/
theorem curry_app_vertex {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y) (k : K _⦋0⦌) :
    (curry f).app (op ⦋0⦌) k = functionSpaceVertexEquiv A Y (lift (𝟙 A) (SSet.const k) ≫ f) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id]
  conv_lhs => rw [← SSet.yonedaEquiv.apply_symm_apply k, ← SSet.yonedaEquiv_comp]
  congr 1
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [CartesianMonoidalCategory.rightUnitor_hom]
  · rw [Category.assoc, Category.assoc, lift_snd, comp_const, whiskerLeft_snd]
    have hk : SSet.yonedaEquiv.symm k = (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    rw [hk, comp_const, comp_const]

/-- The internal uncurrying map sends the vertex of `g` to the vertex of `uncurry g`. -/
theorem ihomUncurry_vertex {A K Y : SSet.{u}} (g : K ⟶ (ihom A).obj Y) :
    (ihomUncurry A K Y).app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom A).obj Y) g) =
      functionSpaceVertexEquiv (A ⊗ K) Y (uncurry g) := by
  conv_lhs => rw [← curry_uncurry g, ← functionSpaceVertexEquiv_curry]
  change (ihomCurry A K Y ≫ ihomUncurry A K Y).app _ _ = _
  rw [ihomCurry_ihomUncurry]
  rfl

/-- Vertices of an uncurried map. -/
theorem uncurry_app_vertex {K P Z : SSet.{u}} (g : P ⟶ (ihom K).obj Z) (k : K _⦋0⦌) (p : P _⦋0⦌) :
    (uncurry g).app (op ⦋0⦌) (k, p) =
      ((functionSpaceVertexEquiv K Z).symm (g.app (op ⦋0⦌) p)).app (op ⦋0⦌) k := by
  have h := curry_app_vertex (uncurry g) p
  rw [curry_uncurry] at h
  rw [h, Equiv.symm_apply_apply]
  change _ = (uncurry g).app _ ((lift (𝟙 K) (SSet.const p)).app _ k)
  congr 1
  refine Prod.ext rfl ?_
  change p = (SSet.const p).app (op ⦋0⦌) k
  simp [SSet.const_app]

section CurryFull

variable (A K Y : SSet.{u}) (R : (A ⟶ Y) → Prop)

/-- The full subcategory of `Fun(A, Y)` on the functors satisfying `R`. -/
abbrev funSub : ((ihom A).obj Y).Subcomplex :=
  fullSubcategory _ fun v ↦ R ((functionSpaceVertexEquiv A Y).symm (HomotopyCategory.objEquiv v))

/-- The full subcategory of `Fun(A × K, Y)` on the functors satisfying `R` levelwise. -/
abbrev levelwiseSub : ((ihom (A ⊗ K)).obj Y).Subcomplex :=
  fullSubcategory _ fun v ↦ ∀ k : K _⦋0⦌,
    R (lift (𝟙 A) (SSet.const k) ≫
      (functionSpaceVertexEquiv (A ⊗ K) Y).symm (HomotopyCategory.objEquiv v))

private theorem curryFull_vertex (p : (levelwiseSub A K Y R : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    ((functionSpaceVertexEquiv K ((ihom A).obj Y)).symm
      (((levelwiseSub A K Y R).ι ≫ ihomCurry A K Y).app (op ⦋0⦌) p)).app (op ⦋0⦌) k =
      functionSpaceVertexEquiv A Y (lift (𝟙 A) (SSet.const k) ≫
        (functionSpaceVertexEquiv (A ⊗ K) Y).symm p.val) := by
  have hp : p.val = functionSpaceVertexEquiv (A ⊗ K) Y
      ((functionSpaceVertexEquiv (A ⊗ K) Y).symm p.val) := (Equiv.apply_symm_apply _ _).symm
  change ((functionSpaceVertexEquiv K _).symm ((ihomCurry A K Y).app _ p.val)).app _ k = _
  conv_lhs => rw [hp, functionSpaceVertexEquiv_curry, Equiv.symm_apply_apply]
  exact curry_app_vertex _ k

/-- The map `Fun_R^{lw}(A × K, Y) ⟶ Fun(K, Fun_R(A, Y))` given by currying. -/
def curryFullHom : (levelwiseSub A K Y R : SSet.{u}) ⟶ (ihom K).obj (funSub A Y R : SSet.{u}) :=
  curry (Subcomplex.lift (uncurry ((levelwiseSub A K Y R).ι ≫ ihomCurry A K Y))
    (range_le_fullSubcategory_of_vertices _ _ fun ⟨k, p⟩ ↦ by
      change R ((functionSpaceVertexEquiv A Y).symm
        ((uncurry ((levelwiseSub A K Y R).ι ≫ ihomCurry A K Y)).app (op ⦋0⦌) (k, p)))
      rw [uncurry_app_vertex, curryFull_vertex, Equiv.symm_apply_apply]
      exact (mem_fullSubcategory_obj_zero _ _).1 p.property k))

/-- `curryFullHom` is the restriction of the internal currying map. -/
theorem curryFullHom_ι : curryFullHom A K Y R ≫ (ihom K).map (funSub A Y R).ι =
    (levelwiseSub A K Y R).ι ≫ ihomCurry A K Y := by
  rw [curryFullHom, ← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]

/-- The inverse map `Fun(K, Fun_R(A, Y)) ⟶ Fun_R^{lw}(A × K, Y)` given by uncurrying. -/
def curryFullInv : (ihom K).obj (funSub A Y R : SSet.{u}) ⟶ (levelwiseSub A K Y R : SSet.{u}) :=
  Subcomplex.lift ((ihom K).map (funSub A Y R).ι ≫ ihomUncurry A K Y)
    (range_le_fullSubcategory_of_vertices _ _ fun q ↦ by
      intro k
      let g := (functionSpaceVertexEquiv K (funSub A Y R : SSet.{u})).symm q
      have hq : q = functionSpaceVertexEquiv K _ g := (Equiv.apply_symm_apply _ _).symm
      change R (lift (𝟙 A) (SSet.const k) ≫ (functionSpaceVertexEquiv (A ⊗ K) Y).symm
        ((ihomUncurry A K Y).app _ (((ihom K).map (funSub A Y R).ι).app _ q)))
      rw [hq, functionSpaceVertexEquiv_post, ihomUncurry_vertex, Equiv.symm_apply_apply]
      have hv := curry_app_vertex (uncurry (g ≫ (funSub A Y R).ι)) k
      rw [curry_uncurry] at hv
      have hm := (mem_fullSubcategory_obj_zero _ _).1 (g.app (op ⦋0⦌) k).property
      change R ((functionSpaceVertexEquiv A Y).symm ((g ≫ (funSub A Y R).ι).app (op ⦋0⦌) k)) at hm
      rwa [hv, Equiv.symm_apply_apply] at hm)

/-- `curryFullInv` is the restriction of the internal uncurrying map. -/
theorem curryFullInv_ι : curryFullInv A K Y R ≫ (levelwiseSub A K Y R).ι =
    (ihom K).map (funSub A Y R).ι ≫ ihomUncurry A K Y :=
  Subcomplex.lift_ι _ _

/-- **Currying of levelwise full subcategories.**
`Fun_R^{lw}(A × K, Y) ≅ Fun(K, Fun_R(A, Y))`. -/
def curryFullIso : (levelwiseSub A K Y R : SSet.{u}) ≅ (ihom K).obj (funSub A Y R : SSet.{u}) where
  hom := curryFullHom A K Y R
  inv := curryFullInv A K Y R
  hom_inv_id := by
    apply (cancel_mono (levelwiseSub A K Y R).ι).1
    rw [Category.assoc, curryFullInv_ι, ← Category.assoc, curryFullHom_ι, Category.assoc,
      ihomCurry_ihomUncurry, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono ((ihom K).map (funSub A Y R).ι)).1
    rw [Category.assoc, curryFullHom_ι, ← Category.assoc, curryFullInv_ι, Category.assoc,
      ihomUncurry_ihomCurry, Category.comp_id, Category.id_comp]

end CurryFull


section Homotopies

/-- Homotopic functors induce homotopic restriction functors. -/
theorem areHomotopic_pre_app {T M : SSet.{u}} [M.Quasicategory] {ψ ψ' : T ⟶ M}
    (h : AreHomotopic ψ ψ') (Y : SSet.{u}) [Y.Quasicategory] :
    AreHomotopic ((pre ψ).app Y) ((pre ψ').app Y) := by
  have : SSet.coherentIso.{u}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ ψ ψ').1 h
  let : ((ihom T).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have key : ∀ (x : SSet.coherentIso.{u} _⦋0⦌) (φ : T ⟶ M), lift (𝟙 T) (SSet.const x) ≫ H = φ →
      lift (𝟙 ((ihom M).obj Y)) (SSet.const x) ≫
        curry (lift (lift (fst T _) (snd T _ ≫ snd _ _) ≫ H) (snd T _ ≫ fst _ _) ≫
          (ihom.ev M).app Y) = (pre φ).app Y := by
    intro x φ hφ
    rw [← curry_natural_left, ← curry_uncurry ((pre φ).app Y), uncurry_pre]
    congr 1
    rw [← Category.assoc, ← hφ]
    congr 1
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨_, key _ ψ h₀, key _ ψ' h₁⟩

end Homotopies

/-! ### Restricting precomposition with algebraic morphisms -/

/-- Uncurrying restriction after internal composition (strict identity behind the
comparison of `algebraicPrecomposition` with restriction along an uncurried family). -/
theorem curry_internalComp_pre {K S X M Y B : SSet.{u}} (a : K ⟶ (ihom X).obj M)
    (b : S ⟶ (ihom M).obj Y) (g : B ⟶ X) :
    curry (lift (fst K S ≫ a) (snd K S ≫ b) ≫
      curry (lift (lift (fst X _) (snd X _ ≫ fst _ _) ≫ (ihom.ev X).app M) (snd X _ ≫ snd _ _) ≫
        (ihom.ev M).app Y) ≫ (pre g).app Y) ≫
        ihomUncurry B K Y =
      b ≫ (pre (uncurry (a ≫ (pre g).app M))).app Y := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_ihomUncurry, uncurry_natural_left, uncurry_pre]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_curry_ihom_ev_app, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, id_tensor_pre_app_comp_ev]
  have hx := whisker_exchange g (curry (lift (lift (fst X ((ihom X).obj M ⊗ (ihom M).obj Y))
    (snd X _ ≫ fst _ _) ≫ (ihom.ev X).app M) (snd X _ ≫ snd _ _) ≫ (ihom.ev M).app Y))
  dsimp only [Functor.id_obj] at hx
  slice_lhs 3 4 => rw [hx]
  rw [Category.assoc, whiskerLeft_curry_ihom_ev_app]
  rw [uncurry_pre_app, uncurry_eq a]
  simp only [← Category.assoc]
  congr 1

/-- **Restricted precomposition.** Restricting `algebraicPrecomposition eL Y` along
`g : B ⟶ X` and uncurrying is restriction along the uncurried family
`B × K ⟶ M`, `(b, k) ↦ eL(k)(g b)`. -/
theorem algebraicPrecomposition_restrict {K X M B : SSet.{u}}
    (eL : K ⟶ (algebraicMorphisms X M : SSet.{u})) (Y : SSet.{u}) (g : B ⟶ X) :
    algebraicPrecomposition eL Y ≫
        (ihom K).map ((algebraicMorphisms X Y).ι ≫ (pre g).app Y) ≫ ihomUncurry B K Y =
      (algebraicMorphisms M Y).ι ≫
        (pre (uncurry (eL ≫ (algebraicMorphisms X M).ι ≫ (pre g).app M))).app Y := by
  unfold algebraicPrecomposition
  dsimp only
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ihomUncurry B K Y) (curry_natural_right _ _).symm).trans ?_
  refine (congrArg (fun t ↦ curry t ≫ ihomUncurry B K Y) (Subcomplex.lift_ι_assoc _ _ _)).trans ?_
  exact curry_internalComp_pre _ _ g

end

end PresheafToposCotensors

end HigherToposTheory
