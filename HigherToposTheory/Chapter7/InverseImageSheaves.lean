module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.SheafTopos

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.EvaluationAtTop
import HigherToposTheory.Chapter7.MonotoneCollage
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.StalkFunctors
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Inverse images of sheaves of spaces and constant sheaves

Let `p : X ⟶ Y` be a continuous map of small topological spaces, without any further condition. We
construct a left exact left adjoint `p^* : Shv(Y) ⟶ Shv(X)` of the direct image functor
`p_* : Shv(X) ⟶ Shv(Y)`, `(p_* F)(V) = F(p⁻¹ V)`. So `p_*` is a geometric morphism of ∞-topoi. In
the same way the constant sheaf functor is a left exact left adjoint of the global sections.

* `sheafPullback p`, with `sheafPullback_isLeftAdjoint` and `isLeftExact_sheafPullback`, and
  `sheafGeometricMorphism p`.
* `isCategoricalEquivalence_sheafGlobalSections`: if `X` has exactly one point, then the global
  sections `Shv(X) ⟶ 𝒮` are an equivalence.
* `constantSheafFunctor X : 𝒮 ⟶ Shv(X)`, with `constantSheafFunctor_isLeftAdjoint` and
  `isLeftExact_constantSheafFunctor`.

## Construction

The functor `p^*` is the restriction to `Shv(Y)` of the composite of the left Kan extension of
presheaves along `V ↦ p⁻¹ V` and the sheafification. For injective maps of locally compact Hausdorff
spaces `Chapter7/ClosedBaseChange.lean` has a construction by `K`-sheaves without a sheafification.
Left adjoints are unique, so the two agree whenever both are left adjoint to `p_*`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_opens_of_small (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    Small.{u} (Opens X) :=
  small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective

/-- **Sheafification.** The inclusion of the sheaves of spaces on a small topological space into the
presheaves has a left exact left adjoint. -/
theorem exists_leftAdjoint_sheavesOfSpace_ι (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    ∃ a : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint a (sheavesOfSpace X spaces.{u}).ι ∧ IsLeftExact a := by
  have := small_opens_of_small X
  rw [sheavesOfSpace, sheafObjects_eq_latticeSheafObjects]
  exact exists_leftAdjoint_latticeSheafObjects_ι (Opens X)

section InverseImage

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]
  (p : C(X, Y))

private theorem exists_leftAdjoint_sheafDirectImage :
    ∃ L : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶
        (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheafDirectImage p spaces.{u}) ∧ IsLeftExact L := by
  have := small_opens_of_small X
  have := small_opens_of_small Y
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨E, hE, hElex⟩ := exists_leftAdjoint_pre_nerveMap_op (preimageOpens p)
    (fun U ↦ ⟨⊤, fun _ _ ↦ trivial⟩) fun U V W hV hW ↦
      ⟨V ⊓ W, inf_le_left, inf_le_right, fun _ hx ↦ ⟨hV hx, hW hx⟩⟩
  obtain ⟨a, ha, halex⟩ := exists_leftAdjoint_sheavesOfSpace_ι X
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ hE ha
  rw [← sheafDirectImage_ι] at h
  exact ⟨_, h.restrict, (isLeftExact_sheavesOfSpace_ι Y admitsFiniteColimits_op_spaces).comp
    (hElex.comp halex)⟩

/-- **The inverse image** `p^* : Shv(Y) ⟶ Shv(X)` of sheaves of spaces along a continuous map `p`,
the left adjoint of `p_*`. -/
def sheafPullback : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  (exists_leftAdjoint_sheafDirectImage p).choose

/-- The inverse image is left adjoint to the direct image. -/
theorem sheafPullback_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (sheafPullback p) (sheafDirectImage p spaces.{u}) :=
  (exists_leftAdjoint_sheafDirectImage p).choose_spec.1

/-- The inverse image of sheaves is left exact. -/
theorem isLeftExact_sheafPullback : IsLeftExact (sheafPullback p) :=
  (exists_leftAdjoint_sheafDirectImage p).choose_spec.2

/-- **The geometric morphism** `Shv(X) ⟶ Shv(Y)` of a continuous map `p : X ⟶ Y`. -/
@[expose] def sheafGeometricMorphism : GeometricMorphism.{u, u + 1}
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) where
  sourceTopos := isInfinityTopos_sheavesOfSpace X
  targetTopos := isInfinityTopos_sheavesOfSpace Y
  pushforward := sheafDirectImage p spaces.{u}
  inverseImage := sheafPullback p
  adjunction := sheafPullback_isLeftAdjoint p
  leftExact := isLeftExact_sheafPullback p

end InverseImage

/-! ### Sheaves on a point -/

section Point

variable {X : Type (u + 1)} [TopologicalSpace X]

private theorem opens_eq_bot_or_top [Subsingleton X] (U : Opens X) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : ∃ x, x ∈ U
  · obtain ⟨x, hx⟩ := h
    exact .inr (Opens.ext (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx))
  · exact .inl (Opens.ext (Set.eq_empty_of_forall_notMem fun x hx ↦ h ⟨x, hx⟩))

/-- On a space with one point, equivalences of sheaves are detected on global sections. -/
private theorem isIso_homMk_of_globalSections [Subsingleton X]
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G)
    (hf : IsIso (homMk (f.map (sheafGlobalSections X spaces.{u})))) : IsIso (homMk f) := by
  refine isIso_homMk_of_forall_mem_basis (B := {⊤}) ?_ ?_ ?_
  · refine Opens.isBasis_iff_cover.2 fun U ↦ ?_
    obtain rfl | rfl := opens_eq_bot_or_top U
    · exact ⟨∅, Set.empty_subset _, sSup_empty.symm⟩
    · exact ⟨{⊤}, subset_rfl, sSup_singleton.symm⟩
  · rintro _ rfl _ rfl
    exact inf_idem _
  · rintro _ rfl
    exact isIso_homMk_of_edge_eq (f.map (sheafGlobalSections X spaces.{u})) _ rfl hf

/-- The open subset of a point given by a proposition. -/
private def opensOfProp [Subsingleton X] : ULift.{u + 1} Prop →o Opens X where
  toFun q := ⟨{_x | q.down}, isOpen_const⟩
  monotone' _ _ h _ hx := h hx

private theorem isSheaf_of_isFinal [Subsingleton X] [Nonempty X]
    (F : nerve (Opens X)ᵒᵖ ⟶ spaces.{u})
    (hF : ∀ U : Opens X, U ≠ ⊤ → IsFinal spaces.{u} (F.app (op ⦋0⦌) (posetOpVertex U))) :
    IsSheaf F := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h : nerveMap (memOrderHom x).monotone.functor.op ≫
      nerveMap (opensOfProp (X := X)).monotone.functor.op = 𝟙 _ := by
    have hU (U : Opens X) : opensOfProp (memOrderHom x U) = U := Opens.ext (Set.ext fun y ↦
      show x ∈ U ↔ y ∈ U from Subsingleton.elim y x ▸ Iff.rfl)
    have : (memOrderHom x).monotone.functor.op ⋙ (opensOfProp (X := X)).monotone.functor.op =
        𝟭 _ := CategoryTheory.Functor.ext (fun U ↦ congrArg op (hU U.unop))
          fun _ _ _ ↦ Subsingleton.elim _ _
    exact congrArg nerveMap this
  have h' := isSheaf_nerveMap_memOrderHom x
    (nerveMap (opensOfProp (X := X)).monotone.functor.op ≫ F) fun q hq ↦ ?_
  · rwa [← Category.assoc, h, Category.id_comp] at h'
  · have hq' : (opensOfProp q : Opens X) ≠ ⊤ := fun e ↦ hq (ULift.down_injective
      (eq_true (show x ∈ (opensOfProp q : Opens X) from e ▸ trivial)))
    have e : (nerveMap (opensOfProp (X := X)).monotone.functor.op ≫ F).app (op ⦋0⦌)
        (posetOpVertex q) = F.app (op ⦋0⦌) (posetOpVertex (opensOfProp q)) :=
      congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    exact e ▸ hF _ hq'

/-- **Sheaves on a point.** If `X` has exactly one point, then the global sections
`Shv(X) ⟶ 𝒮` are an equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_sheafGlobalSections [Small.{u} X] [Subsingleton X] [Nonempty X] :
    SimplicialMap.IsCategoricalEquivalence (sheafGlobalSections X spaces.{u}) := by
  have := small_opens_of_small X
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨R, hR, hev, hfin⟩ := exists_rightAdjoint_evalAtVertex_top (P := Opens X)
  let R' : spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    Subcomplex.lift R (range_le_fullSubcategory_of_vertices _ _ fun A ↦
      isSheaf_of_isFinal _ (hfin A))
  have hR' : R' ≫ (sheavesOfSpace X spaces.{u}).ι = R := Subcomplex.lift_ι _ _
  have hadj : IsQuasicategoryLeftAdjoint (sheafGlobalSections X spaces.{u}) R' :=
    IsQuasicategoryLeftAdjoint.restrict (hR'.symm ▸ hR)
  refine hadj.isCategoricalEquivalence_of_reflects ?_ isIso_homMk_of_globalSections
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR').trans hev)

end Point

/-! ### Constant sheaves -/

section Constant

/-- The direct image to any space does not change the global sections. -/
theorem sheafDirectImage_sheafGlobalSections {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (p : C(X, Y)) (C : SSet.{u}) [C.Quasicategory] :
    sheafDirectImage p C ≫ sheafGlobalSections Y C = sheafGlobalSections X C :=
  sheafDirectImage_sheafEvaluation p C ⊤

variable (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]

private theorem exists_leftAdjoint_sheafGlobalSections :
    ∃ L : spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (sheafGlobalSections X spaces.{u}) ∧ IsLeftExact L := by
  let q : C(X, PUnit.{u + 2}) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  have he := isCategoricalEquivalence_sheafGlobalSections (X := PUnit.{u + 2})
  obtain ⟨t, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 he.categoricalEquivalences
  have h₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁
  have h₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  have h := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₂ h₁) (sheafPullback_isLeftAdjoint q)
  rw [sheafDirectImage_sheafGlobalSections] at h
  refine ⟨_, h, IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ ?_)) (isLeftExact_sheafPullback q)⟩
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩

/-- **The constant sheaf functor** `𝒮 ⟶ Shv(X)`, the left adjoint of the global sections. -/
def constantSheafFunctor : spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  (exists_leftAdjoint_sheafGlobalSections X).choose

/-- The constant sheaf functor is left adjoint to the global sections. -/
theorem constantSheafFunctor_isLeftAdjoint :
    IsQuasicategoryLeftAdjoint (constantSheafFunctor X) (sheafGlobalSections X spaces.{u}) :=
  (exists_leftAdjoint_sheafGlobalSections X).choose_spec.1

/-- The constant sheaf functor is left exact. -/
theorem isLeftExact_constantSheafFunctor : IsLeftExact (constantSheafFunctor X) :=
  (exists_leftAdjoint_sheafGlobalSections X).choose_spec.2

end Constant

end

end HigherToposTheory
