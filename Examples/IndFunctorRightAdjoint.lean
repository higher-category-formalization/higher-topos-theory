module

public import HigherToposTheory.Chapter5.IndFunctorRightAdjoint
public import Mathlib.CategoryTheory.Functor.Flat
import HigherToposTheory.Chapter1.SliceNerve
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import Mathlib.CategoryTheory.Limits.Lattice
import all HigherToposTheory.Chapter4.StrongRetractionColimit

/-!
# Right adjoints of `Ind(F)` for functors between ordinary categories

HTT Proposition 5.3.5.13 for `κ = ω` and the nerve of a functor `F : I ⥤ J` between small ordinary
categories.

* `isRightExact_nerveMap_iff`: `N(F)` is right exact in the sense of HTT Definition 5.3.2.1 if and
  only if `F` is representably coflat, i.e. all comma categories `F / y` are filtered.
* `exists_rightAdjoint_ind_nerveMap_iff`: if `I` has finite colimits, then `Ind(N(F))` has a right
  adjoint if and only if `F` preserves them.
* `finsetImage_rightAdjoint`: let `F` be the functor `S ↦ g(S)` on the poset of finite subsets of
  `ℕ`, for the constant map `g : ℕ → ℕ` with value `0`. Then `N(F)` has no right adjoint, since the
  preimage of `{0}` is infinite, but `Ind(N(F))` has one.
* `finsetInsert_not_exists_rightAdjoint`: the functor `S ↦ S ∪ {0}` preserves all nonempty finite
  joins but not the empty one, and `Ind(N(F))` has no right adjoint.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace IndFunctorRightAdjointExamples

noncomputable section

variable {I J : Type u} [SmallCategory I] [SmallCategory J]

/-! ### Right exactness of ordinary functors -/

/-- The functor `F / y ⥤ J / y`. -/
private def commaToOver (F : I ⥤ J) (y : J) : CostructuredArrow F y ⥤ Over y where
  obj a := Over.mk a.hom
  map f := Over.homMk (F.map f.left) (CostructuredArrow.w f)

private theorem hom_comp_eqToHom_comp {F : I ⥤ J} {y : J} {n : ℕ} {σ : ComposableArrows I n}
    {τ : ComposableArrows (Over y) n} (h : σ ⋙ F = τ ⋙ Over.forget y) {i j : Fin (n + 1)}
    (f : i ⟶ j) : F.map (σ.map f) ≫ eqToHom (Functor.congr_obj h j) ≫ (τ.obj j).hom =
      eqToHom (Functor.congr_obj h i) ≫ (τ.obj i).hom := by
  have h₁ := Functor.congr_hom h f
  change F.map (σ.map f) = eqToHom _ ≫ (τ.map f).left ≫ eqToHom _ at h₁
  rw [h₁]
  simp

/-- A chain in `F / y` is a chain in `I` with a chain in `J / y` over its image in `J`. -/
private theorem isPullback_nerve_costructuredArrow (F : I ⥤ J) (y : J) :
    IsPullback (nerveMap (CostructuredArrow.proj F y)) (nerveMap (commaToOver F y))
      (nerveMap F) (nerveMap (Over.forget y)) := by
  refine .of_forall_isPullback_app fun ⟨⟨n⟩⟩ ↦ (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · rintro (a : ComposableArrows _ n) (b : ComposableArrows _ n) ⟨h₁, h₂⟩
    change a ⋙ CostructuredArrow.proj F y = b ⋙ CostructuredArrow.proj F y at h₁
    change a ⋙ commaToOver F y = b ⋙ commaToOver F y at h₂
    have hobj (i : Fin (n + 1)) : a.obj i = b.obj i := by
      have e₁ : (a.obj i).left = (b.obj i).left := Functor.congr_obj h₁ i
      have e₂ : Over.mk (a.obj i).hom = Over.mk (b.obj i).hom := Functor.congr_obj h₂ i
      generalize a.obj i = p at e₁ e₂
      generalize b.obj i = q at e₁ e₂
      obtain ⟨p, ⟨⟨⟩⟩, s⟩ := p
      obtain ⟨q, ⟨⟨⟩⟩, t⟩ := q
      obtain rfl : p = q := e₁
      exact congrArg CostructuredArrow.mk (eq_of_heq (Comma.mk.inj e₂).2.2)
    refine CategoryTheory.Functor.ext hobj fun i j f ↦ ?_
    apply CostructuredArrow.proj_faithful.map_injective
    have h := Functor.congr_hom h₁ f
    simpa [eqToHom_map] using h
  · intro (σ : ComposableArrows I n) (τ : ComposableArrows (Over y) n) h
    change σ ⋙ F = τ ⋙ Over.forget y at h
    let ρ : ComposableArrows (CostructuredArrow F y) n :=
      { obj i := CostructuredArrow.mk (Y := σ.obj i)
          (eqToHom (Functor.congr_obj h i) ≫ (τ.obj i).hom)
        map f := CostructuredArrow.homMk (σ.map f) (hom_comp_eqToHom_comp h f) }
    refine ⟨ρ, rfl, ?_⟩
    change ρ ⋙ commaToOver F y = τ
    have hobj (i : Fin (n + 1)) : (ρ ⋙ commaToOver F y).obj i = τ.obj i := by
      change Over.mk (eqToHom (Functor.congr_obj h i) ≫ (τ.obj i).hom) = τ.obj i
      have e : F.obj (σ.obj i) = (τ.obj i).left := Functor.congr_obj h i
      have mk_eq {z : J} (a : Over y) (e : z = a.left) :
          Over.mk (eqToHom e ≫ a.hom) = a := by
        subst e
        rw [eqToHom_refl, Category.id_comp]
        obtain ⟨_, ⟨⟨⟩⟩, _⟩ := a
        rfl
      exact mk_eq (τ.obj i) e
    refine CategoryTheory.Functor.ext hobj fun i j f ↦ ?_
    apply (Over.forget y).map_injective
    have h' := Functor.congr_hom h f
    simp only [Functor.map_comp, eqToHom_map]
    exact h'

/-- The nerve of a functor `F` between small categories is right exact in the sense of HTT
Definition 5.3.2.1 if and only if `F` is representably coflat. -/
theorem isRightExact_nerveMap_iff (F : I ⥤ J) :
    IsRightExact (nerveMap F) ↔ RepresentablyCoflat F := by
  have key (y : (nerve J) _⦋0⦌) : IsFiltered (pullback (nerveMap F)
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ nerve J))) ↔
        CategoryTheory.IsFiltered (CostructuredArrow F (nerveEquiv y)) := by
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    have hy : (SSet.const (nerveEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ nerve J) = nervePoint y :=
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const (X := nerve J) (nerveEquiv.symm y)).trans
        (Equiv.apply_symm_apply _ _).symm)
    have hp : (nerveOvercategoryIso J y).hom ≫ nerveMap (Over.forget y) =
        simplicialOvercategoryProjection (nervePoint y) := by
      ext ⟨⟨n⟩⟩ x
      exact nerveOvercategoryIso_projection_app y n x
    rw [hy, Equiv.apply_symm_apply, ← isFiltered_nerve_iff_ordinary]
    have e : pullback (nerveMap F) (simplicialOvercategoryProjection (nervePoint y)) ≅
        pullback (nerveMap F) (nerveMap (Over.forget y)) :=
      asIso (pullback.map _ _ _ _ (𝟙 _) (nerveOvercategoryIso J y).hom (𝟙 _) (by simp)
        (by rw [Category.comp_id]; exact hp.symm))
    exact isKappaFiltered_iff_of_iso
      (e ≪≫ (isPullback_nerve_costructuredArrow F y).isoPullback.symm) _
  constructor
  · refine fun h ↦ ⟨fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (nerveEquiv (C := J)).surjective y
    exact (key y).1 (h.isKappaFiltered_pullback_simplicialOvercategoryProjection _)
  · exact fun h ↦ isKappaRightExact_of_isKappaFiltered_pullback_simplicialOvercategoryProjection
      Cardinal.isRegular_aleph0 _ fun y ↦ (key y).2 (h.filtered _)

/-- Let `I` have finite colimits. The functor `Ind(N(F))` between ∞-categories of Ind-objects has a
right adjoint if and only if `F` preserves finite colimits. -/
theorem exists_rightAdjoint_ind_nerveMap_iff [HasFiniteColimits I] (F : I ⥤ J)
    {G : (indObjects (nerve I) Cardinal.aleph0.{u} : SSet.{u + 1}) ⟶
      (indObjects (nerve J) Cardinal.aleph0.{u} : SSet.{u + 1})}
    (hG : IsIndFunctor (nerveMap F) Cardinal.isRegular_aleph0 G) :
    (∃ H, IsQuasicategoryLeftAdjoint G H) ↔ PreservesFiniteColimits F := by
  rw [← preservesFiniteColimits_iff_coflat, ← isRightExact_nerveMap_iff]
  exact hG.isKappaRightExact_tfae.out 3 1

/-! ### Finite subsets of `ℕ` -/

/-- Direct image of finite subsets of `ℕ` along `g`. -/
abbrev finsetImage (g : ℕ → ℕ) : Finset ℕ ⥤ Finset ℕ :=
  (Finset.image_mono g).functor

/-- Direct images preserve finite unions. -/
instance preservesFiniteColimits_finsetImage (g : ℕ → ℕ) :
    PreservesFiniteColimits (finsetImage g) := by
  classical
  refine ⟨fun K _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  let U : Cocone D := {
    pt := Finset.univ.biUnion D.obj
    ι := { app := fun k ↦ homOfLE (Finset.subset_biUnion_of_mem D.obj (Finset.mem_univ k)) } }
  refine IsColimit.mk (fun s ↦ homOfLE ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fun _ _ _ ↦ Subsingleton.elim _ _
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (leOfHom (hc.desc U) ha)
  exact leOfHom (s.ι.app k) (Finset.mem_image_of_mem g hk)

/-- For the constant map `g = 0` on `ℕ`, the direct image functor on finite subsets has no right
adjoint, but the induced functor on Ind-objects has one. -/
theorem finsetImage_rightAdjoint
    {G : (indObjects (nerve (Finset ℕ)) Cardinal.aleph0.{0} : SSet.{1}) ⟶
      (indObjects (nerve (Finset ℕ)) Cardinal.aleph0.{0} : SSet.{1})}
    (hG : IsIndFunctor (nerveMap (finsetImage fun _ ↦ 0)) Cardinal.isRegular_aleph0 G) :
    (¬ ∃ H, IsQuasicategoryLeftAdjoint (nerveMap (finsetImage fun _ ↦ 0)) H) ∧
      ∃ H, IsQuasicategoryLeftAdjoint G H := by
  refine ⟨fun ⟨H, adj⟩ ↦ ?_, (exists_rightAdjoint_ind_nerveMap_iff _ hG).2 inferInstance⟩
  -- The value `R` of a right adjoint at `{0}` would contain every finite subset.
  obtain ⟨a⟩ := adj.nonempty_adjunction
  let r := H.app (op ⦋0⦌) (nerveEquiv.symm {0})
  have key (S : Finset ℕ) : S ⊆ nerveEquiv r := by
    have e : (nerve (Finset ℕ)).Edge (nerveEquiv.symm ((finsetImage fun _ ↦ 0).obj S))
        (nerveEquiv.symm {0}) := nerve.homEquiv.symm (homOfLE (by
      intro x hx
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_singleton_self 0))
    obtain ⟨e', -⟩ := exists_edge_of_homotopyCategory_hom
      (a.homEquiv (HomotopyCategory.mk (nerveEquiv.symm S)) (HomotopyCategory.mk _)
        (HomotopyCategory.homMk e))
    exact leOfHom (nerve.homEquiv e')
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (nerveEquiv r)
  exact hn (key {n} (Finset.mem_singleton_self n))

/-- The functor `S ↦ S ∪ {0}` on finite subsets of `ℕ`. -/
abbrev finsetInsert : Finset ℕ ⥤ Finset ℕ :=
  Monotone.functor (f := fun S ↦ insert 0 S) fun _ _ h ↦ Finset.insert_subset_insert 0 h

/-- The functor `S ↦ S ∪ {0}` does not preserve the empty union, and the induced functor on
Ind-objects has no right adjoint. -/
theorem finsetInsert_not_exists_rightAdjoint
    {G : (indObjects (nerve (Finset ℕ)) Cardinal.aleph0.{0} : SSet.{1}) ⟶
      (indObjects (nerve (Finset ℕ)) Cardinal.aleph0.{0} : SSet.{1})}
    (hG : IsIndFunctor (nerveMap finsetInsert) Cardinal.isRegular_aleph0 G) :
    ¬ ∃ H, IsQuasicategoryLeftAdjoint G H := by
  rw [exists_rightAdjoint_ind_nerveMap_iff _ hG]
  intro _
  have h : IsInitial (finsetInsert.obj ∅) :=
    IsInitial.isInitialObj finsetInsert _ (isInitialBot (α := Finset ℕ))
  exact absurd (leOfHom (h.to ∅) (Finset.mem_insert_self 0 ∅)) (Finset.notMem_empty 0)

end

end IndFunctorRightAdjointExamples
