module

public import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.PushoutPasting

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Families of functors

A family of functors `X ⟶ Z` with parameters in `T` is a map `T ⟶ Fun(X, Z)`, or a functor
`X ⟶ Fun(T, Z)`. The operations `swapFamily` and `swapCylinder` exchange the two descriptions. The
second one allows us to construct a family by a construction with a single functor whose values are
in the ∞-category `Fun(T, Z)`, where pullback squares and final objects are detected pointwise.

The last part has two lifting properties of full subcategories: a natural transformation between
functors to a full subcategory, and an equivalence in it, are the same as in the ambient ∞-category.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

namespace SliceClassification

variable {T X Z : SSet.{u}}

/-! ### Exchange of parameters -/

/-- A family of functors with an additional parameter in `S`, with the roles of `X` and `T`
exchanged. -/
@[expose] def swapCylinder {S : SSet.{u}} (H : X ⊗ S ⟶ (ihom T).obj Z) : T ⊗ S ⟶ (ihom X).obj Z :=
  curry (lift (snd X (T ⊗ S) ≫ fst T S)
    (lift (fst X (T ⊗ S)) (snd X (T ⊗ S) ≫ snd T S)) ≫ uncurry H)

/-- A functor `X ⟶ Fun(T, Z)` as a functor `T ⟶ Fun(X, Z)`. -/
@[expose] def swapFamily (g : X ⟶ (ihom T).obj Z) : T ⟶ (ihom X).obj Z :=
  curry ((β_ X T).hom ≫ uncurry g)

@[simp]
theorem swapFamily_swapFamily (g : X ⟶ (ihom T).obj Z) : swapFamily (swapFamily g) = g := by
  rw [swapFamily, swapFamily, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
    Category.id_comp, curry_uncurry]

/-- The value of an exchanged cylinder at a vertex of the parameter. -/
theorem const_swapCylinder {S : SSet.{u}} (H : X ⊗ S ⟶ (ihom T).obj Z) (s : S _⦋0⦌) :
    lift (𝟙 T) (SSet.const s) ≫ swapCylinder H = swapFamily (lift (𝟙 X) (SSet.const s) ≫ H) := by
  rw [swapCylinder, swapFamily, ← curry_natural_left, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (fun k ↦ curry (k ≫ uncurry H)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

theorem ι₀_swapCylinder (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom T).obj Z) :
    SSet.ι₀ ≫ swapCylinder H = swapFamily (SSet.ι₀ ≫ H) :=
  const_swapCylinder H _

theorem ι₁_swapCylinder (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom T).obj Z) :
    SSet.ι₁ ≫ swapCylinder H = swapFamily (SSet.ι₁ ≫ H) :=
  const_swapCylinder H _

/-- The components of an exchanged cylinder. -/
theorem swapCylinder_evaluation {S : SSet.{u}} (H : X ⊗ S ⟶ (ihom T).obj Z) (t : T _⦋0⦌)
    (x : X _⦋0⦌) : (lift (SSet.const t) (𝟙 S) ≫ swapCylinder H) ≫ evalAtVertex x Z =
      (lift (SSet.const x) (𝟙 S) ≫ H) ≫ evalAtVertex t Z := by
  rw [comp_evalAtVertex, comp_evalAtVertex, swapCylinder, ← curry_natural_left, uncurry_curry,
    uncurry_natural_left, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry H) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The values of a family of functors. -/
theorem swapFamily_evaluation (g : X ⟶ (ihom T).obj Z) (x : X _⦋0⦌) :
    swapFamily g ≫ evalAtVertex x Z = (functionSpaceVertexEquiv T Z).symm (g.app (op ⦋0⦌) x) := by
  obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv T Z).surjective (g.app (op ⦋0⦌) x)
  rw [← hF, Equiv.symm_apply_apply, swapFamily, comp_evalAtVertex, uncurry_curry, ← Category.assoc,
    lift_braiding_hom]
  have hx : SSet.const x ≫ g = (SSet.const (functionSpaceVertexEquiv T Z F) : T ⟶ _) := by
    rw [SSet.const_comp, hF]
  have h : lift (𝟙 T) (SSet.const x) ≫ uncurry g =
      lift (𝟙 T) (𝟙 T) ≫ uncurry (SSet.const x ≫ g) := by
    rw [uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, Category.id_comp]
  have h' : (SSet.const (functionSpaceVertexEquiv T Z F) : T ⟶ (ihom T).obj Z) =
      curry (fst T T ≫ F) := by
    apply uncurry_injective
    rw [uncurry_curry, ← LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint F T,
      LeanFormalizations.Quasicategories.functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  rw [h, hx, h', uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Restriction of a family of functors along a functor. -/
theorem comp_swapFamily {X' : SSet.{u}} (k : X' ⟶ X) (g : T ⟶ (ihom X).obj Z) :
    k ≫ swapFamily g = swapFamily (g ≫ (pre k).app Z) := by
  apply uncurry_injective
  rw [uncurry_natural_left, swapFamily, swapFamily, uncurry_curry, uncurry_curry, ← Category.assoc,
    BraidedCategory.braiding_naturality_right, Category.assoc, uncurry_pre_app]

/-- Change of the parameter of a family of functors. -/
theorem swapFamily_pre {T' : SSet.{u}} (t : T' ⟶ T) (g : T ⟶ (ihom X).obj Z) :
    swapFamily g ≫ (pre t).app Z = swapFamily (t ≫ g) := by
  rw [← swapFamily_swapFamily (swapFamily g ≫ (pre t).app Z), ← comp_swapFamily,
    swapFamily_swapFamily]

/-- The values of an exchanged cylinder at a vertex of `X`. -/
theorem swapCylinder_comp_evaluation {S : SSet.{u}} (H : X ⊗ S ⟶ (ihom T).obj Z) (x : X _⦋0⦌) :
    swapCylinder H ≫ evalAtVertex x Z = uncurry (lift (SSet.const x) (𝟙 S) ≫ H) := by
  rw [comp_evalAtVertex, swapCylinder, uncurry_curry, uncurry_natural_left, ← Category.assoc]
  refine congrArg (· ≫ uncurry H) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- The values of an exchanged family. -/
theorem swapFamily_app (g : T ⟶ (ihom X).obj Z) (x : X _⦋0⦌) :
    (swapFamily g).app (op ⦋0⦌) x = functionSpaceVertexEquiv T Z (g ≫ evalAtVertex x Z) := by
  rw [← Equiv.symm_apply_eq, ← swapFamily_evaluation, swapFamily_swapFamily]

/-- Evaluation at a vertex after restriction along a map. -/
theorem pre_evaluation {A B : SSet.{u}} (k : A ⟶ B) (a : A _⦋0⦌) :
    (pre k).app Z ≫ evalAtVertex a Z = evalAtVertex (k.app (op ⦋0⦌) a) Z := by
  have h := comp_swapFamily k (𝟙 ((ihom B).obj Z))
  rw [Category.id_comp] at h
  have h₁ := swapFamily_evaluation (swapFamily ((pre k).app Z)) a
  rw [swapFamily_swapFamily] at h₁
  have h₂ := swapFamily_evaluation (swapFamily (𝟙 ((ihom B).obj Z))) (k.app (op ⦋0⦌) a)
  rw [swapFamily_swapFamily, Category.id_comp] at h₂
  rw [h₁, h₂, ← h]
  rfl

/-- Equivalent functors `X ⟶ Fun(T, Z)` correspond to equivalent functors `T ⟶ Fun(X, Z)`. -/
theorem areHomotopic_swapFamily [Z.Quasicategory] {f g : X ⟶ (ihom T).obj Z}
    (h : AreHomotopic f g) : AreHomotopic (swapFamily f) (swapFamily g) := by
  have := functorSimplicialSet_quasicategory T Z
  have := functorSimplicialSet_quasicategory X Z
  have := coherentIso_kanComplex.{u}
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom (C := (ihom T).obj Z)
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom (C := (ihom X).obj Z)
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨swapCylinder H,
      (const_swapCylinder H _).trans (congrArg swapFamily h₀),
      (const_swapCylinder H _).trans (congrArg swapFamily h₁)⟩

/-! ### Pullback squares and final objects in functor categories -/

private theorem exists_pullback_evaluation [Z.Quasicategory]
    (hZ : IsCartesianFibration (arrowEndpoint Z 1)) (p : (Λ[2, 2] : SSet.{u}) ⟶ (ihom T).obj Z)
    (t : T _⦋0⦌) : ∃ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ Z,
      simplicialLeftConeDiagram.app _ ≫ c = p ≫ evalAtVertex t Z ∧ IsLimitDiagram c := by
  obtain ⟨c, hc⟩ := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hZ (p ≫ evalAtVertex t Z)
  exact ⟨_, (simplicialOvercategoryVertexEquiv _ c).property,
    (isInfinityLimit_iff_isLimitDiagram _ c).1 hc⟩

/-- Functor categories have pullbacks if the target has. -/
theorem isCartesianFibration_arrowEndpoint_functor [Z.Quasicategory]
    (hZ : IsCartesianFibration (arrowEndpoint Z 1)) (T : SSet.{u}) :
    IsCartesianFibration (arrowEndpoint ((ihom T).obj Z) 1) := by
  have := functorSimplicialSet_quasicategory T Z
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  obtain ⟨c, hc, hlim, -⟩ := exists_pointwiseLimitDiagram p (exists_pullback_evaluation hZ p)
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

theorem isPullbackSquare_functor_of_pointwise [Z.Quasicategory]
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom T).obj Z}
    (h : ∀ t : T _⦋0⦌, IsPullbackSquare (σ ≫ evalAtVertex t Z)) : IsPullbackSquare σ :=
  isLimitDiagram_functor_of_pointwise _ fun t ↦
    (congrArg IsLimitDiagram (Category.assoc _ _ _)).mpr (h t)

theorem isPullbackSquare_evaluation [Z.Quasicategory]
    (hZ : IsCartesianFibration (arrowEndpoint Z 1))
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom T).obj Z} (h : IsPullbackSquare σ) (t : T _⦋0⦌) :
    IsPullbackSquare (σ ≫ evalAtVertex t Z) := by
  let c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ (ihom T).obj Z :=
    horn22LeftConeIsoSquare.hom ≫ σ
  exact (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp
    ((isLimitDiagram_functor_iff c (exists_pullback_evaluation hZ _)).1 h t)

theorem isFinal_functor_of_pointwise [Z.Quasicategory] {o : ((ihom T).obj Z) _⦋0⦌}
    (h : ∀ t : T _⦋0⦌, IsFinal Z ((evalAtVertex t Z).app (op ⦋0⦌) o)) :
    IsFinal ((ihom T).obj Z) o := by
  rw [isFinal_iff_isLimitDiagram_empty]
  exact isLimitDiagram_functor_of_pointwise _ fun t ↦
    (congrArg (IsLimitDiagram (K := ⊥_ SSet.{u})) (SSet.const_comp _ _)).mpr
      ((isFinal_iff_isLimitDiagram_empty _).1 (h t))

/-- Left exact functors preserve final objects. -/
theorem isFinal_app_of_isLeftExact {F : X ⟶ Z} (hF : IsLeftExact F) {t : X _⦋0⦌}
    (ht : IsFinal X t) : IsFinal Z (F.app (op ⦋0⦌) t) := by
  have hfin : (⊥_ SSet.{u}).Finite := by
    let E : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}
    have : IsEmpty (⊥_ SSet.{u}).N :=
      ⟨fun x ↦ ((initial.to E).app (op ⦋x.dim⦌) x.simplex).elim⟩
    exact ⟨inferInstance⟩
  rw [isFinal_iff_isLimitDiagram_empty] at ht ⊢
  exact (congrArg (IsLimitDiagram (K := ⊥_ SSet.{u})) (SSet.const_comp _ _)).mp
    (hF.isLimitDiagram_postcomp hfin ht)

/-! ### Full subcategories -/

/-- Functors to a full subcategory are equivalent if they are equivalent as functors to the ambient
category. -/
theorem areHomotopic_of_comp_fullSubcategory_ι [Z.Quasicategory] {A : Z.Subcomplex}
    (hA : ∃ P, A = fullSubcategory Z P) {f g : X ⟶ (A : SSet.{u})}
    (h : AreHomotopic (f ≫ A.ι) (g ≫ A.ι)) : AreHomotopic f g := by
  obtain ⟨P, rfl⟩ := hA
  have : (fullSubcategory Z P : SSet.{u}).Quasicategory := inferInstance
  have := coherentIso_kanComplex.{u}
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  have hH : Subcomplex.range H ≤ fullSubcategory Z P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ (mem_fullSubcategory_obj_zero _ _).1 ?_
    have hz : z.2 = coherentIso.x₀ ∨ z.2 = coherentIso.x₁ := by
      have hw : ∀ w : WalkingIso.{u}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
        rintro ⟨⟨b⟩⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (hw (nerveEquiv z.2)).imp (nerveEquiv.injective ·) (nerveEquiv.injective ·)
    obtain ⟨x, w⟩ := z
    obtain rfl | rfl := hz
    · exact (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) x).symm ▸
        (f.app (op ⦋0⦌) x).property
    · exact (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) x).symm ▸
        (g.app (op ⦋0⦌) x).property
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨Subcomplex.lift H hH, ?_, ?_⟩ <;>
    apply (cancel_mono (fullSubcategory Z P).ι).1
  · rw [Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [Category.assoc, Subcomplex.lift_ι, h₁]

/-- A cylinder with ends in a full subcategory lies in the full subcategory. -/
theorem exists_cylinder_lift {A : Z.Subcomplex} (hA : ∃ P, A = fullSubcategory Z P)
    (K : X ⊗ (Δ[1] : SSet.{u}) ⟶ Z) (f g : X ⟶ (A : SSet.{u})) (h₀ : SSet.ι₀ ≫ K = f ≫ A.ι)
    (h₁ : SSet.ι₁ ≫ K = g ≫ A.ι) :
    ∃ K' : X ⊗ (Δ[1] : SSet.{u}) ⟶ (A : SSet.{u}), K' ≫ A.ι = K ∧ SSet.ι₀ ≫ K' = f ∧
      SSet.ι₁ ≫ K' = g := by
  obtain ⟨P, rfl⟩ := hA
  have hK : Subcomplex.range K ≤ fullSubcategory Z P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ (mem_fullSubcategory_obj_zero _ _).1 ?_
    obtain ⟨x, w⟩ := z
    have hw (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    obtain rfl | rfl := hw t
    · exact (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) x).symm ▸
        (f.app (op ⦋0⦌) x).property
    · exact (ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) x).symm ▸
        (g.app (op ⦋0⦌) x).property
  refine ⟨Subcomplex.lift K hK, Subcomplex.lift_ι _ _, ?_, ?_⟩ <;>
    apply (cancel_mono (fullSubcategory Z P).ι).1
  · rw [Category.assoc, Subcomplex.lift_ι, h₀]
  · rw [Category.assoc, Subcomplex.lift_ι, h₁]

/-- The inclusion of a full subcategory reflects equivalences. -/
theorem isIso_homMk_of_fullSubcategory_ι [Z.Quasicategory] {A : Z.Subcomplex}
    (hA : ∃ P, A = fullSubcategory Z P) {x y : (A : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : IsIso (homMk (e.map A.ι))) : IsIso (homMk e) := by
  obtain ⟨P, rfl⟩ := hA
  have := (isFullyFaithful_fullSubcategory_ι P).ordinary.some.reflectsIsomorphisms
  have : IsIso ((mapHomotopyCategory (fullSubcategory Z P).ι).map (homMk e)) := h
  exact isIso_of_reflects_iso _ (mapHomotopyCategory (fullSubcategory Z P).ι)

end SliceClassification

end

end HigherToposTheory
