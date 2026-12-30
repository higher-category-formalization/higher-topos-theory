module

public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter3.CatInfinityOpposite
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter1.CoherentRealizationOpposite

/-!
# The functors given by the edges of `Cat_∞`

An edge of `Cat_∞` is a functor `F : C ⟶ D` (`catInfinityEdgeOf F`). `AreEquivalentFunctors` is the
relation between functors of being conjugate, up to homotopy, by categorical equivalences.

* `AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic`: homotopic edges
  `Δ[1] ⟶ Cat_∞` are given by equivalent functors.
* `areEquivalentFunctors_ambientOppositeEdgeFunctor`: the functor that
  `ambientOppositeEdgeFunctor` assigns to the opposite of the edge `F` is equivalent to `F`.
* `AreEquivalentFunctors.of_opposite`: the functor `C ↦ Cᵒᵖ` on `Cat_∞` sends `F` to a functor that
  is equivalent to `Fᵒᵖ`.
* Preservation of small colimits and limits, and accessibility between presentable ∞-categories,
  depend only on the equivalence class of a functor.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Equivalent functors -/

/-- Two functors are equivalent if they form a square with categorical equivalences on the two
other sides that commutes up to homotopy. -/
@[expose] def AreEquivalentFunctors {A B A' B' : SSet.{u}} (f : A ⟶ B) (f' : A' ⟶ B') : Prop :=
  ∃ (a : A ⟶ A') (b : B ⟶ B'), categoricalEquivalences a ∧ categoricalEquivalences b ∧
    AreHomotopic (f ≫ b) (a ≫ f')

namespace AreEquivalentFunctors

private theorem exists_inverse {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ s : B ⟶ A, categoricalEquivalences s ∧ AreHomotopic (e ≫ s) (𝟙 A) ∧
      AreHomotopic (s ≫ e) (𝟙 B) := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h₂, h₁⟩,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

variable {A B A' B' A'' B'' : SSet.{u}} {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''}

/-- Homotopic functors are equivalent. -/
theorem of_areHomotopic {g : A ⟶ B} (h : AreHomotopic f g) : AreEquivalentFunctors f g :=
  ⟨𝟙 A, 𝟙 B, categoricalEquivalences.of_isIso _, categoricalEquivalences.of_isIso _,
    by simpa using h⟩

/-- Every functor is equivalent to itself. -/
theorem refl (f : A ⟶ B) : AreEquivalentFunctors f f := of_areHomotopic (.refl f)

/-- Equivalence of functors is transitive. -/
theorem trans (h : AreEquivalentFunctors f f') (h' : AreEquivalentFunctors f' f'') :
    AreEquivalentFunctors f f'' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨a', b', ha', hb', hab'⟩ := h'
  refine ⟨a ≫ a', b ≫ b', categoricalEquivalences.comp_mem _ _ ha ha',
    categoricalEquivalences.comp_mem _ _ hb hb', ?_⟩
  have h₁ := hab.comp_right b'
  have h₂ := hab'.comp_left a
  simp only [Category.assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Equivalence of functors between ∞-categories is symmetric. -/
theorem symm [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    (h : AreEquivalentFunctors f f') : AreEquivalentFunctors f' f := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨a', ha', -, ha₂⟩ := exists_inverse ha
  obtain ⟨b', hb', hb₁, -⟩ := exists_inverse hb
  refine ⟨a', b', ha', hb', ?_⟩
  have h₁ : AreHomotopic (a' ≫ (f ≫ b) ≫ b') (a' ≫ (a ≫ f') ≫ b') :=
    (hab.comp_right b').comp_left a'
  have h₂ : AreHomotopic (a' ≫ f ≫ b ≫ b') (a' ≫ f) := by
    simpa only [Category.assoc, Category.comp_id] using (hb₁.comp_left (a' ≫ f))
  have h₃ : AreHomotopic (a' ≫ a ≫ f' ≫ b') (f' ≫ b') := by
    simpa only [Category.assoc, Category.id_comp] using ha₂.comp_right (f' ≫ b')
  simp only [Category.assoc] at h₁
  exact (h₂.symm.trans (h₁.trans h₃)).symm

/-- Isomorphisms on the two sides do not change a functor up to equivalence. -/
theorem of_iso (a : A ≅ A') (b : B ≅ B') (h : f ≫ b.hom = a.hom ≫ f') :
    AreEquivalentFunctors f f' :=
  ⟨a.hom, b.hom, categoricalEquivalences.of_isIso _, categoricalEquivalences.of_isIso _,
    h ▸ .refl _⟩

/-- Transport along equalities of the source and the target gives an equivalent functor. -/
theorem eqToHom_conj {A A' B B' : SSet.{u}} (hA : A = A') (hB : B' = B) (f : A' ⟶ B') :
    AreEquivalentFunctors (eqToHom hA ≫ f ≫ eqToHom hB) f := by
  subst hA hB
  simpa using refl f

/-- Two functors that are equivalent to a third one through a cospan are equivalent. -/
theorem of_cospan [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    [A''.Quasicategory] [B''.Quasicategory] (h : AreEquivalentFunctors f f'')
    (h' : AreEquivalentFunctors f' f'') : AreEquivalentFunctors f f' :=
  h.trans h'.symm

/-- The opposites of equivalent functors are equivalent. -/
theorem op [B'.Quasicategory] (h : AreEquivalentFunctors f f') :
    AreEquivalentFunctors (opFunctor.map f) (opFunctor.map f') := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨opFunctor.map a, opFunctor.map b, (categoricalEquivalences_op_iff _).2 ha,
    (categoricalEquivalences_op_iff _).2 hb, ?_⟩
  simpa only [Functor.map_comp] using hab.op

/-- A functor is equivalent to the opposite of its opposite. -/
theorem opOp (f : A ⟶ B) :
    AreEquivalentFunctors (opFunctor.map (opFunctor.map f)) f :=
  of_iso (opFunctorCompOpFunctorIso.app A) (opFunctorCompOpFunctorIso.app B)
    (opFunctorCompOpFunctorIso.hom.naturality f)

/-- Functors with equivalent opposites are equivalent. -/
theorem of_op [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    (h : AreEquivalentFunctors (opFunctor.map f) (opFunctor.map f')) :
    AreEquivalentFunctors f f' := by
  have (X : SSet.{u}) [X.Quasicategory] : X.op.Quasicategory := quasicategory_op
  exact (opOp f).symm.trans (h.op.trans (opOp f'))

/-- Functors whose lifts to a larger universe are equivalent are equivalent. -/
theorem of_ulift [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    (h : AreEquivalentFunctors ((SSet.uliftFunctor.{u + 1, u}).map f)
      ((SSet.uliftFunctor.{u + 1, u}).map f')) : AreEquivalentFunctors f f' := by
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨a, rfl⟩ := ff.map_surjective a
  obtain ⟨b, rfl⟩ := ff.map_surjective b
  have key {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {e : X ⟶ Y}
      (he : categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u}).map e)) :
      categoricalEquivalences e := by
    have := (quasicategory_ulift_iff.{u, u + 1} X).2 inferInstance
    have := (quasicategory_ulift_iff.{u, u + 1} Y).2 inferInstance
    obtain ⟨s, -, h₁, h₂⟩ := exists_inverse he
    obtain ⟨s, rfl⟩ := ff.map_surjective s
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id] at h₁ h₂
    exact (categoricalEquivalences_iff_exists_inverse e).2 ⟨s,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_uliftFunctor_map h₁),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_uliftFunctor_map h₂)⟩
  refine ⟨a, b, key ha, key hb, areHomotopic_of_uliftFunctor_map ?_⟩
  simpa only [Functor.map_comp] using hab

/-- Preservation of small colimits is invariant under equivalence of functors. -/
theorem preservesSmallColimits_iff {A B A' B' : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : AreEquivalentFunctors f f') :
    PresheafAmbient.PreservesSmallColimits.{u, v} f ↔
      PresheafAmbient.PreservesSmallColimits.{u, v} f' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact preservesSmallColimits_iff_of_homotopic_equivalences ha hb hab.symm

private theorem preservesSmallLimits_of {A B A' B' : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : AreEquivalentFunctors f f') (hf : PreservesSmallLimits.{u, v} f) :
    PreservesSmallLimits.{u, v} f' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨s, hs, -, hs₂⟩ := exists_inverse ha
  have h₁ : AreHomotopic (s ≫ f ≫ b) f' := by
    refine (hab.comp_left s).trans ?_
    simpa only [Category.assoc, Category.id_comp] using hs₂.comp_right f'
  have hs' : PreservesSmallLimits.{u, v} s := PreservesSmallLimits.of_categoricalEquivalences hs
  have hb' : PreservesSmallLimits.{u, v} b := PreservesSmallLimits.of_categoricalEquivalences hb
  have hfb : PreservesSmallLimits.{u, v} (f ≫ b) := PreservesSmallLimits.comp @hf @hb'
  have hsfb : PreservesSmallLimits.{u, v} (s ≫ f ≫ b) := PreservesSmallLimits.comp @hs' @hfb
  have key := preservesSmallLimits_iff_of_areHomotopic.{u, v} h₁
  rwa [← key]

/-- Preservation of small limits is invariant under equivalence of functors. -/
theorem preservesSmallLimits_iff {A B A' B' : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : AreEquivalentFunctors f f') :
    PreservesSmallLimits.{u, v} f ↔ PreservesSmallLimits.{u, v} f' :=
  ⟨h.preservesSmallLimits_of, h.symm.preservesSmallLimits_of⟩

private theorem isAccessibleFunctor_of {A B A' B' : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : AreEquivalentFunctors f f') (hA' : IsPresentableQuasicategory.{u, v} A')
    (hB : IsPresentableQuasicategory.{u, v} B) (hf : IsAccessibleFunctor.{u, v} f) :
    IsAccessibleFunctor.{u, v} f' := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨s, hs, -, hs₂⟩ := exists_inverse ha
  have h₁ : AreHomotopic (s ≫ f ≫ b) f' := by
    refine (hab.comp_left s).trans ?_
    simpa only [Category.assoc, Category.id_comp] using hs₂.comp_right f'
  exact (isAccessibleFunctor_iff_of_areHomotopic h₁).1
    ((IsAccessibleFunctor.of_categoricalEquivalences hs hA').comp
      (hf.comp (.of_categoricalEquivalences hb hB)))

/-- Accessibility of functors between presentable ∞-categories is invariant under equivalence. -/
theorem isAccessibleFunctor_iff {A B A' B' : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : AreEquivalentFunctors f f') (hA : IsPresentableQuasicategory.{u, v} A)
    (hB : IsPresentableQuasicategory.{u, v} B) :
    IsAccessibleFunctor.{u, v} f ↔ IsAccessibleFunctor.{u, v} f' := by
  obtain ⟨a, b, ha, hb, -⟩ := id h
  exact ⟨h.isAccessibleFunctor_of
      ((isPresentableQuasicategory_iff_of_categoricalEquivalences ha).1 hA) hB,
    h.symm.isAccessibleFunctor_of hA
      ((isPresentableQuasicategory_iff_of_categoricalEquivalences hb).1 hB)⟩

end AreEquivalentFunctors

/-! ### Edges of `Cat∞` -/

/-- The edge of `Cat∞` given by a functor. -/
abbrev catInfinityEdgeOf {C D : SmallQuasicategory.{u}} (F : C.1 ⟶ D.1) :
    (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u} :=
  ((catInfinity.edgeEquiv C D).symm F).val

/-- Every edge of `Cat∞` is given by a functor, whose source and target are the values at the
endpoints. -/
theorem exists_eq_catInfinityEdgeOf (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u})
    {C D : SmallQuasicategory.{u}}
    (hC : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = C)
    (hD : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = D) :
    ∃ F : C.1 ⟶ D.1, e = catInfinityEdgeOf F :=
  ⟨catInfinity.edgeEquiv C D ⟨e, hC, hD⟩,
    (congrArg Subtype.val ((catInfinity.edgeEquiv C D).symm_apply_apply ⟨e, hC, hD⟩)).symm⟩

private theorem intervalMap_ext {n : ℕ} {f g : (Δ[n] : SSet.{u}) ⟶ Δ[1]}
    (h : ∀ i, stdSimplex.objEquiv (SSet.yonedaEquiv f) i =
      stdSimplex.objEquiv (SSet.yonedaEquiv g) i) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i : 3
  exact h i

private abbrev vtx (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The triangle `(0,0) → (1,0) → (1,1)` of the square. -/
private def lowerTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (stdSimplex.σ 1) (stdSimplex.σ 0)

/-- The triangle `(0,0) → (0,1) → (1,1)` of the square. -/
private def upperTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (stdSimplex.σ 0) (stdSimplex.σ 1)

private theorem lowerTriangle_two : stdSimplex.δ (2 : Fin 3) ≫ lowerTriangle.{u} =
    lift (𝟙 _) (vtx 0) := by
  rw [lowerTriangle, comp_lift]
  congr 1 <;> refine intervalMap_ext fun i ↦ ?_ <;> fin_cases i <;> rfl

private theorem lowerTriangle_zero : stdSimplex.δ (0 : Fin 3) ≫ lowerTriangle.{u} =
    lift (vtx 1) (𝟙 _) := by
  rw [lowerTriangle, comp_lift]
  congr 1 <;> refine intervalMap_ext fun i ↦ ?_ <;> fin_cases i <;> rfl

private theorem upperTriangle_two : stdSimplex.δ (2 : Fin 3) ≫ upperTriangle.{u} =
    lift (vtx 0) (𝟙 _) := by
  rw [upperTriangle, comp_lift]
  congr 1 <;> refine intervalMap_ext fun i ↦ ?_ <;> fin_cases i <;> rfl

private theorem upperTriangle_zero : stdSimplex.δ (0 : Fin 3) ≫ upperTriangle.{u} =
    lift (𝟙 _) (vtx 1) := by
  rw [upperTriangle, comp_lift]
  congr 1 <;> refine intervalMap_ext fun i ↦ ?_ <;> fin_cases i <;> rfl

private theorem triangle_one : stdSimplex.δ (1 : Fin 3) ≫ upperTriangle.{u} =
    stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle := by
  rw [upperTriangle, lowerTriangle, comp_lift, comp_lift]
  congr 1 <;> refine intervalMap_ext fun i ↦ ?_ <;> fin_cases i <;> rfl

/-- The value of an edge of `Cat∞` at an endpoint. -/
private abbrev endpoint (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) (i : Fin 2) :
    SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ i ≫ e))

private theorem exists_component {X : SSet.{u + 1}} {f g : X ⟶ catInfinity.{u}}
    (β : SSet.Homotopy f g) (hβ : ∀ x : X _⦋0⦌, IsIso (SSet.HomotopyCategory.homMk
      (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x))) (x : X _⦋0⦌)
    {C D : SmallQuasicategory.{u}}
    (hC : endpoint (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ β.h) 1 = C)
    (hD : endpoint (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ β.h) 0 = D) :
    ∃ F : C.1 ⟶ D.1, categoricalEquivalences F ∧
      lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ β.h = catInfinityEdgeOf F := by
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf _ hC hD
  refine ⟨F, (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1 ?_, hF⟩
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 (hβ x)
  refine (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I.ofEq ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, hF]
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

/-- Homotopic edges of `Cat∞` are given by equivalent functors. -/
theorem AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic {C D C' D' : SmallQuasicategory.{u}}
    {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (h : AreHomotopic (catInfinityEdgeOf F) (catInfinityEdgeOf F')) :
    AreEquivalentFunctors F F' := by
  obtain ⟨β, hβ⟩ := h.exists_homotopy
  have h₀ : lift (𝟙 (Δ[1] : SSet.{u + 1})) (vtx 0) ≫ β.h = catInfinityEdgeOf F := β.h₀
  have h₁ : lift (𝟙 (Δ[1] : SSet.{u + 1})) (vtx 1) ≫ β.h = catInfinityEdgeOf F' := β.h₁
  have hF := ((catInfinity.edgeEquiv C D).symm F).property
  have hF' := ((catInfinity.edgeEquiv C' D').symm F').property
  have corner (i j : Fin 2) (h : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) :
      stdSimplex.δ i ≫ lift (vtx j) (𝟙 _) ≫ h =
        stdSimplex.δ j.rev ≫ lift (𝟙 _) (vtx i.rev) ≫ h := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [comp_lift, comp_lift]
    congr 1 <;> refine intervalMap_ext fun k ↦ ?_ <;> fin_cases k <;> fin_cases i <;>
      fin_cases j <;> rfl
  obtain ⟨a, ha, ha'⟩ := exists_component β hβ (stdSimplex.obj₀Equiv.symm 0) (C := C) (D := C')
    (by unfold endpoint; rw [corner]; exact (congrArg (fun e ↦ endpoint e 1) h₀).trans hF.1)
    (by unfold endpoint; rw [corner]; exact (congrArg (fun e ↦ endpoint e 1) h₁).trans hF'.1)
  obtain ⟨b, hb, hb'⟩ := exists_component β hβ (stdSimplex.obj₀Equiv.symm 1) (C := D) (D := D')
    (by unfold endpoint; rw [corner]; exact (congrArg (fun e ↦ endpoint e 0) h₀).trans hF.2)
    (by unfold endpoint; rw [corner]; exact (congrArg (fun e ↦ endpoint e 0) h₁).trans hF'.2)
  have diagonal (i : Fin 2) : stdSimplex.δ i ≫ stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle.{u + 1} =
      stdSimplex.δ i ≫ lift (𝟙 _) (vtx i.rev) := by
    rw [lowerTriangle, comp_lift, comp_lift, comp_lift]
    congr 1 <;> refine intervalMap_ext fun k ↦ ?_ <;> fin_cases k <;> fin_cases i <;> rfl
  obtain ⟨K, hK⟩ := exists_eq_catInfinityEdgeOf
    (stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ β.h) (C := C) (D := D') (by
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 1), diagonal,
        Category.assoc]
      exact (congrArg (fun e ↦ endpoint e 1) h₀).trans hF.1) (by
      rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 0), diagonal,
        Category.assoc]
      exact (congrArg (fun e ↦ endpoint e 0) h₁).trans hF'.2)
  have t₁ : AreHomotopic K (F ≫ b) := catInfinity_twoSimplex_areHomotopic (lowerTriangle ≫ β.h)
    (by rw [← Category.assoc, lowerTriangle_two]; exact h₀)
    (by rw [← Category.assoc, lowerTriangle_zero]; exact hb') hK
  have t₂ : AreHomotopic K (a ≫ F') := catInfinity_twoSimplex_areHomotopic (upperTriangle ≫ β.h)
    (by rw [← Category.assoc, upperTriangle_two]; exact ha')
    (by rw [← Category.assoc, upperTriangle_zero]; exact h₁)
    (by rw [← Category.assoc, triangle_one, Category.assoc]; exact hK)
  exact ⟨a, b, ha, hb, t₁.symm.trans t₂⟩

/-! ### The functor of an opposite edge -/

private theorem opObjEquiv_yonedaEquiv_opIso {X : SSet.{w}} {n : ℕ} (f : (Δ[n] : SSet.{w}) ⟶ X) :
    opObjEquiv (SSet.yonedaEquiv ((stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map f)) =
      SSet.yonedaEquiv f := by
  change f.app (op ⦋n⦌) (opObjEquiv ((stdSimplex.opIso ⦋n⦌).inv.app (op ⦋n⦌)
    (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))) = f.app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  congr 1
  apply stdSimplex.ext
  intro i
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev i

private theorem intervalPathSubsingleton : Subsingleton
    (SimplicialThickening.Path (coherentIntervalSource.{u}).as coherentIntervalTarget.as) :=
  SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
    exact (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁

private theorem ambientOppositeEdgeFunctor_equivalent {X Y : SmallQuasicategory.{w}}
    (e : CoherentNerveEdge (C := ambientOppositeQuasicategories.{w}) (op X) (op Y)) :
    AreEquivalentFunctors (ambientOppositeEdgeFunctor e.val)
      (catInfinity.homVertexEquiv Y X
        (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{w}) (op X) (op Y) e)) := by
  have hX : ambientOppositeEdgeSource e.val = X :=
    congrArg unop ((congrArg (fun p ↦ coherentNerveVertexEquiv ambientOppositeQuasicategories.{w}
      (SSet.yonedaEquiv p)) (edgeEndpointPoint_zero e.val)).trans e.property.1)
  have hY : ambientOppositeEdgeTarget e.val = Y :=
    congrArg unop ((congrArg (fun p ↦ coherentNerveVertexEquiv ambientOppositeQuasicategories.{w}
      (SSet.yonedaEquiv p)) (edgeEndpointPoint_one e.val)).trans e.property.2)
  obtain ⟨e, he⟩ := e
  dsimp only at hX hY
  subst hX hY
  exact .refl _

set_option backward.isDefEq.respectTransparency false in
/-- The edge of `ambientOppositeCatInfinity` opposite to the edge given by a functor `F` has an
edge functor equivalent to `F`. -/
theorem areEquivalentFunctors_ambientOppositeEdgeFunctor {C D : SmallQuasicategory.{w}}
    (F : C.1 ⟶ D.1) :
    AreEquivalentFunctors (ambientOppositeEdgeFunctor ((stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (catInfinityEdgeOf F) ≫ catInfinity.oppositeIso.{w}.hom)) F := by
  let e := catInfinityEdgeOf F
  let n : CoherentNerveEdge (show catInfinitySimplicial.{w} from C) D :=
    (catInfinity.edgeEquiv C D).symm F
  let e' : (Δ[1] : SSet.{w + 1}) ⟶ ambientOppositeCatInfinity.{w} :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e ≫ catInfinity.oppositeIso.{w}.hom
  have hY : SSet.yonedaEquiv e' =
      catInfinity.oppositeIso.{w}.hom.app (op ⦋1⦌) (opObjEquiv.symm (SSet.yonedaEquiv e)) := by
    dsimp only [e']
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    congr 1
    apply opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact opObjEquiv_yonedaEquiv_opIso e
  let G : NativeCoherentOpposite.O (cosimplicialThickening.{w + 1}.obj ⦋1⦌) ⟶
      ambientOppositeQuasicategories.{w} := enrichedOppositeFunctor (SSet.yonedaEquiv e)
  have hE' : SSet.yonedaEquiv e' = NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌ ≫ G := by
    rw [hY]
    rfl
  have h₀ : (SSet.yonedaEquiv e').obj coherentIntervalSource = op D := by
    rw [hE']
    exact congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2)
  have h₁ : (SSet.yonedaEquiv e').obj coherentIntervalTarget = op C := by
    rw [hE']
    exact congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1)
  let n' : CoherentNerveEdge (C := ambientOppositeQuasicategories.{w}) (op D) (op C) :=
    ⟨e', (coherentNerveEdge_source e').trans h₀, (coherentNerveEdge_target e').trans h₁⟩
  have hn : coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{w}) (op D) (op C) n' =
      coherentNerveEdgeEquiv (C := catInfinitySimplicial.{w}) C D n := by
    rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeEquiv_apply]
    congr 1
    have r₀ : (NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌).obj coherentIntervalSource =
        op coherentIntervalTarget := rfl
    have r₁ : (NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌).obj coherentIntervalTarget =
        op coherentIntervalSource := rfl
    have hComp := RightMappingComparison.homMap_comp
      (F := NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌) (G := G)
      (H := SSet.yonedaEquiv e') hE'.symm
      r₀ r₁
      (show G.obj (op coherentIntervalTarget) = op D from
        congrArg op ((coherentNerveEdge_target e).symm.trans n.property.2))
      (show G.obj (op coherentIntervalSource) = op C from
        congrArg op ((coherentNerveEdge_source e).symm.trans n.property.1))
      h₀ h₁
    change _ ≫ RightMappingComparison.homMap (SSet.yonedaEquiv e') _ _ = _
    rw [← hComp, ← Category.assoc]
    have hPath : coherentIntervalPathIso.{w + 1}.hom ≫
        RightMappingComparison.homMap (NativeCoherentOpposite.revForward.{w + 1} ⦋1⦌) r₀ r₁ =
        coherentIntervalPathIso.{w + 1}.hom := by
      let := intervalPathSubsingleton.{w + 1}
      exact SimplicialThickening.hom_ext_of_subsingleton _ _
    refine (congrArg (· ≫ _) hPath).trans ?_
    rfl
  have h := ambientOppositeEdgeFunctor_equivalent n'
  rw [hn] at h
  rwa [show catInfinity.homVertexEquiv C D
      (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{w}) C D n) = F from
    (catInfinity.edgeEquiv C D).apply_symm_apply F] at h

/-- The edge that the opposite functor assigns to the edge of `F` is given by a functor
equivalent to the opposite of `F`. -/
theorem AreEquivalentFunctors.of_opposite {C D C' D' : SmallQuasicategory.{u}}
    {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (h : catInfinityEdgeOf F ≫ catInfinityOpposite = catInfinityEdgeOf F') :
    AreEquivalentFunctors F' (opFunctor.map F) :=
  .of_catInfinityEdgeOf_areHomotopic (D' := oppositeQuasicategory D) (C' := oppositeQuasicategory C)
    (h ▸ areHomotopic_edge_catInfinityOpposite F)

end

end HigherToposTheory
