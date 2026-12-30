module

public import HigherToposTheory.Chapter5.SimultaneousKanColimitSubdiagrams
public import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
public import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter4.PointedColimitGeometricConverse

import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter2.RightMappingSpaces
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.FilteredStageUnion
import HigherToposTheory.Chapter5.Filtered
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.SetTheory.Cardinal.Arithmetic
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import LeanFormalizations.Quasicategories.MappingSpaceTransport

/-!
# Small colimit subdiagrams and retracts for filtered colimits of representables

Formalizes [HTT Lemma 5.4.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=447)
and [HTT Proposition 5.4.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=448)
(April 9, 2017, printed pp. 429–430).

Given uncountable regular cardinals `κ < τ`, a `τ`-small quasicategory `C`
whose right mapping spaces have `κ`-small Kan models, a `τ`-filtered indexing
quasicategory `K`, and a colimit cone `p̄ : K▷ ⟶ P(C)` extending `p ≫ j`:
1. (**HTT Lemma 5.4.3.3**) There exist a `τ`-small simplicial set `K'` and a
   map `i : K' ⟶ K` such that the restricted cone `i▷ ≫ p̄` is still a colimit
   diagram in `P(C)`.
2. (**HTT Proposition 5.4.3.4**) The colimit apex `X` of `p̄` is a retract of
   `j(c)` in the homotopy category of `P(C)` for some vertex `c` of `C`.

The proof passes via HTT Proposition 5.3.1.18 to a `τ`-filtered poset `A`, forms
the lower-ideal subcomplexes of the shrunk pointed-spaces pullback for each
evaluation vertex `c`, applies an accessible functorial Kan fibrant replacement
built from the small object argument on horn inclusions, invokes HTT Lemma
5.4.3.2 on the `τ`-small family indexed by vertices of `C`, and returns to the
subposet `U ⊆ A` via cofinality of `N(U) ↪ N(downwardClosure U)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
  HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ## Section 1: Accessible functorial Kan fibrant replacement -/

section AccessibleKanReplacement

attribute [local instance] Cardinal.fact_isRegular_aleph0

private abbrev kanHornGenerators := SSet.modelCategoryQuillen.J.{u}

private theorem kanHornGenerator_sourcePresentable (a : kanHornGenerators.{u}.toSet) :
    IsFinitelyPresentable.{u} a.val.left := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u} (Λ[n + 1, i] : SSet.{u}))

private theorem kanHornGenerator_targetPresentable (a : kanHornGenerators.{u}.toSet) :
    IsFinitelyPresentable.{u} a.val.right := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.modelCategoryQuillen.J f at hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact inferInstanceAs (IsFinitelyPresentable.{u} (Δ[n + 1] : SSet.{u}))

private abbrev accessibleKanFactorization :=
  smallObjectFactorization kanHornGenerators.{u} Cardinal.aleph0.{u}
    kanHornGenerator_sourcePresentable

/-- Functor sending a simplicial set `X` to the arrow `X ⟶ ⊤`. -/
private def toTerminalArrowFunctor : SSet.{u} ⥤ Arrow SSet.{u} where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 (⊤_ SSet.{u})) (terminal.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

private instance : PreservesFilteredColimitsOfSize.{u, u} toTerminalArrowFunctor.{u} where
  preserves_filtered_colimits J _ _ := by
    refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact hc
    · let coc : Cocone ((Functor.const J).obj (⊤_ SSet.{u})) :=
        { pt := ⊤_ SSet.{u}
          ι := { app := fun _ ↦ 𝟙 (⊤_ SSet.{u}), naturality := fun _ _ _ ↦ by simp } }
      change IsColimit coc
      exact
        { desc := fun s ↦ s.ι.app (CategoryTheory.IsFiltered.nonempty (C := J)).some
          fac := fun s j ↦ by
            let j₀ := (CategoryTheory.IsFiltered.nonempty (C := J)).some
            have h1 := s.w (CategoryTheory.IsFiltered.leftToMax j j₀)
            have h2 := s.w (CategoryTheory.IsFiltered.rightToMax j j₀)
            simp only [Functor.const_obj_map] at h1 h2
            exact (Category.id_comp _).trans (h2.symm.trans h1)
          uniq := fun s m hm ↦ (Category.id_comp m).symm.trans
            (hm (CategoryTheory.IsFiltered.nonempty (C := J)).some) }

/-- An accessible (filtered-colimit-preserving) Kan fibrant replacement functor
obtained from the small object factorization of `X ⟶ ⊤` against Kan horns. -/
private def accessibleKanReplacement : SSet.{u} ⥤ SSet.{u} :=
  toTerminalArrowFunctor.{u} ⋙ accessibleKanFactorization.{u}.Z

/-- The canonical anodyne replacement map `X ⟶ accessibleKanReplacement.obj X`. -/
private def accessibleKanReplacementUnit : 𝟭 SSet.{u} ⟶ accessibleKanReplacement.{u} where
  app X := accessibleKanFactorization.i.app (Arrow.mk (terminal.from X))
  naturality _ _ f := accessibleKanFactorization.i.naturality (toTerminalArrowFunctor.map f)

private theorem anodyneExtensions_accessibleKanReplacementUnit (X : SSet.{u}) :
    anodyneExtensions (accessibleKanReplacementUnit.app X) := by
  rw [anodyneExtensions_eq_llp_rlp]
  exact weakSaturation_le_llp_rlp kanHornGenerators.{u} _
    (accessibleKanFactorization.hi (Arrow.mk (terminal.from X)))

private theorem simplicialGeometricWeakEquivalences_accessibleKanReplacementUnit (X : SSet.{u}) :
    simplicialGeometricWeakEquivalences (accessibleKanReplacementUnit.app X) :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (anodyneExtensions_accessibleKanReplacementUnit X)

private theorem kanComplex_accessibleKanReplacement (X : SSet.{u}) :
    (accessibleKanReplacement.obj X).KanComplex := by
  have hf : Fibration (accessibleKanFactorization.p.app (Arrow.mk (terminal.from X))) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (accessibleKanFactorization.hp (Arrow.mk (terminal.from X)))
  have hterm : accessibleKanFactorization.p.app (Arrow.mk (terminal.from X)) =
      terminal.from (accessibleKanReplacement.obj X) :=
    terminal.hom_ext _ _
  exact (isFibrant_iff _).2 (hterm ▸ hf)

private instance : PreservesFilteredColimitsOfSize.{u, u} accessibleKanReplacement.{u} where
  preserves_filtered_colimits J _ _ := by
    let : IsCardinalFiltered J Cardinal.aleph0.{u} :=
      (isCardinalFiltered_aleph0_iff J).2 inferInstance
    let : (smallObjectFactorizationFunctor kanHornGenerators.{u} Cardinal.aleph0.{u}
        kanHornGenerator_sourcePresentable).IsCardinalAccessible Cardinal.aleph0.{u} :=
      isCardinalAccessible_smallObjectFactorizationFunctor _ _ _
        kanHornGenerator_targetPresentable
    let : PreservesColimitsOfShape J (smallObjectFactorizationFunctor kanHornGenerators.{u}
        Cardinal.aleph0.{u} kanHornGenerator_sourcePresentable) :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible _ Cardinal.aleph0.{u} J
    let : PreservesColimitsOfShape J accessibleKanFactorization.{u}.Z := by
      change PreservesColimitsOfShape J
        (smallObjectFactorizationFunctor kanHornGenerators.{u} Cardinal.aleph0.{u}
          kanHornGenerator_sourcePresentable ⋙ (evaluation _ _).obj (1 : Fin 3))
      infer_instance
    dsimp only [accessibleKanReplacement]
    infer_instance

end AccessibleKanReplacement

/-! ## Section 2: Lower ideals, downward closures, and cofinality -/

section PosetLowerIdeals

variable {A : Type u} [PartialOrder A]

/-- Inclusion functor for a subset `S : Set A` into `A`. -/
private abbrev setInclusionFunctor (S : Set A) : S ⥤ A :=
  S.mono_coe.functor

/-- The subcomplex of `nerve A` spanned by chains lying below `a`. -/
private def lowerIdealSub (a : A) : (nerve A).Subcomplex where
  obj _ := Set.ofPred fun s ↦ ∀ i, s.obj i ≤ a
  map f _ hs i := hs (f.unop.toOrderHom i)

private theorem lowerIdealSub_mono : Monotone (lowerIdealSub (A := A)) :=
  fun _ _ hab _ _ hs i ↦ (hs i).trans hab

private theorem iSup_lowerIdealSub : (⨆ a : A, lowerIdealSub a) = ⊤ := by
  apply top_unique
  intro n s _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨s.obj (Fin.last n.unop.len), fun i ↦ leOfHom (s.map (homOfLE (Fin.le_last i)))⟩

/-- The downward closure of a subset `U ⊆ A`. -/
private abbrev downwardClosureSet (U : Set A) : Set A :=
  Set.ofPred fun a ↦ ∃ u ∈ U, a ≤ u

/-- The subcomplex of `nerve A` equal to the union of lower ideals `lowerIdealSub u` for `u ∈ U`. -/
private abbrev downwardClosureSub (U : Set A) : (nerve A).Subcomplex :=
  ⨆ u : U, lowerIdealSub u.1

private theorem mem_downwardClosureSub_iff (U : Set A) {n : SimplexCategoryᵒᵖ}
    (s : (nerve A).obj n) :
    s ∈ (downwardClosureSub U).obj n ↔ ∀ i, s.obj i ∈ downwardClosureSet U := by
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩ i
    exact ⟨u, hu, h i⟩
  · intro h
    obtain ⟨u, hu, hlast⟩ := h (Fin.last n.unop.len)
    exact ⟨⟨u, hu⟩, fun i ↦ (leOfHom (s.map (homOfLE (Fin.le_last i)))).trans hlast⟩

/-- The canonical isomorphism `nerve (downwardClosureSet U) ≅ downwardClosureSub U`. -/
private def nerveDownwardClosureIso (U : Set A) :
    nerve (downwardClosureSet U) ≅ (downwardClosureSub U : SSet.{u}) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun s ↦
        ⟨s ⋙ setInclusionFunctor (downwardClosureSet U),
          (mem_downwardClosureSub_iff U _).2 (fun i ↦ (s.obj i).2)⟩
      invFun := fun s ↦
        { obj := fun i ↦ ⟨s.1.obj i, (mem_downwardClosureSub_iff U s.1).1 s.2 i⟩
          map := fun f ↦ homOfLE (leOfHom (s.1.map f)) }
      left_inv := fun _ ↦
        ComposableArrows.ext (fun _ ↦ rfl) (by intros; apply Subsingleton.elim)
      right_inv := fun _ ↦ Subtype.ext
        (ComposableArrows.ext (fun _ ↦ rfl) (by intros; apply Subsingleton.elim)) })
    (fun _ ↦ by
      ext _
      exact Subtype.ext
        (ComposableArrows.ext (fun _ ↦ rfl) (by intros; apply Subsingleton.elim)))

private theorem nerveDownwardClosureIso_hom_ι (U : Set A) :
    (nerveDownwardClosureIso U).hom ≫ (downwardClosureSub U).ι =
      nerveMap (setInclusionFunctor (downwardClosureSet U)) := by
  ext n s
  rfl

/-- Inclusion functor `U ⥤ downwardClosureSet U`. -/
private def subposetToDownwardClosureFunctor (U : Set A) :
    U ⥤ downwardClosureSet U where
  obj u := ⟨u.1, u.1, u.2, le_rfl⟩
  map f := homOfLE (leOfHom f)

/-- Every finite subset of a filtered poset has an upper bound. -/
private theorem exists_upperBound_finset_of_isFiltered {P : Type u} [PartialOrder P]
    [CategoryTheory.IsFiltered P] (T : Finset P) : ∃ m : P, ∀ x ∈ T, x ≤ m := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨m⟩ := CategoryTheory.IsFiltered.nonempty (C := P)
    exact ⟨m, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a s _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨CategoryTheory.IsFiltered.max a m, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with hxa | hxs
    · rw [hxa]
      exact leOfHom (CategoryTheory.IsFiltered.leftToMax a m)
    · exact (hm x hxs).trans (leOfHom (CategoryTheory.IsFiltered.rightToMax a m))

/-- Every filtered subposet `U ⊆ A` includes cofinally into its downward closure. -/
private theorem isCofinal_nerveMap_subposetToDownwardClosure (U : Set A)
    [CategoryTheory.IsFiltered U] :
    IsCofinal (nerveMap (subposetToDownwardClosureFunctor U)) := by
  classical
  rw [isCofinal_nerveMap_iff]
  intro d
  let S := {u : U // d.1 ≤ u.1}
  let G : S ⥤ StructuredArrow d (subposetToDownwardClosureFunctor U) :=
    { obj := fun u ↦ StructuredArrow.mk (homOfLE u.2 : d ⟶ ⟨u.1.1, u.1.1, u.1.2, le_rfl⟩)
      map := fun f ↦ StructuredArrow.homMk (homOfLE (leOfHom f)) (Subsingleton.elim _ _) }
  let H : StructuredArrow d (subposetToDownwardClosureFunctor U) ⥤ S :=
    { obj := fun x ↦ ⟨x.right, leOfHom x.hom⟩
      map := fun f ↦ homOfLE (leOfHom f.right) }
  let e : S ≌ StructuredArrow d (subposetToDownwardClosureFunctor U) :=
    CategoryTheory.Equivalence.mk G H
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _))
      (NatIso.ofComponents (fun _ ↦ StructuredArrow.isoMk (Iso.refl _) (Subsingleton.elim _ _))
        (fun _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)))
  have hS : IsKappaFiltered (nerve S) Cardinal.aleph0.{u} := by
    rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
    intro T hT
    have hfin : T.Finite := (hasCardinalLT_aleph0_iff T).1 hT
    obtain ⟨u₀, hu₀, hdu₀⟩ := d.2
    let f : T → U := fun t ↦ t.1.1
    have hfin_im : (Set.range f).Finite := by
      let : Finite T := hfin.to_subtype
      exact Set.finite_range f
    let T' : Finset U := insert ⟨u₀, hu₀⟩ hfin_im.toFinset
    obtain ⟨m, hm⟩ := exists_upperBound_finset_of_isFiltered T'
    have hdm : d.1 ≤ m.1 := hdu₀.trans (hm ⟨u₀, hu₀⟩ (Finset.mem_insert_self _ _))
    refine ⟨⟨m, hdm⟩, fun t ht ↦ ?_⟩
    exact hm t.1 (Finset.mem_insert_of_mem (hfin_im.mem_toFinset.2 ⟨⟨t, ht⟩, rfl⟩))
  have hwS : IsWeaklyContractible (nerve S) := hS.isWeaklyContractible
  have hgeo : simplicialGeometricWeakEquivalences (nerveMap e.functor) :=
    simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence e.functor
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hgeo).1 hwS

/-- Inclusion of `nerve U` into `downwardClosureSub U` over `nerve A`. -/
private def nerveSubposetToDownwardClosureSub (U : Set A) :
    nerve U ⟶ (downwardClosureSub U : SSet.{u}) :=
  nerveMap (subposetToDownwardClosureFunctor U) ≫ (nerveDownwardClosureIso U).hom

private theorem nerveSubposetToDownwardClosureSub_ι (U : Set A) :
    nerveSubposetToDownwardClosureSub U ≫ (downwardClosureSub U).ι =
      nerveMap (setInclusionFunctor U) := by
  rw [nerveSubposetToDownwardClosureSub, Category.assoc, nerveDownwardClosureIso_hom_ι]
  ext n s i
  rfl

private theorem isCofinal_nerveSubposetToDownwardClosureSub (U : Set A)
    [CategoryTheory.IsFiltered U] :
    IsCofinal (nerveSubposetToDownwardClosureSub U) :=
  IsCofinal.comp (isCofinal_nerveMap_subposetToDownwardClosure U)
    (isCofinal_of_isIso (nerveDownwardClosureIso U).hom)

/-- The point `{a}` inside `lowerIdealSub a`. -/
private def lowerIdealPoint (a : A) : (Δ[0] : SSet.{u}) ⟶ (lowerIdealSub a : SSet.{u}) :=
  Subcomplex.lift (SSet.const (nerveEquiv.symm a))
    (by
      intro n s hs
      obtain ⟨_, rfl⟩ := hs
      exact fun _ ↦ le_rfl)

private theorem lowerIdealPoint_ι (a : A) :
    lowerIdealPoint a ≫ (lowerIdealSub a).ι = SSet.const (nerveEquiv.symm a) :=
  Subcomplex.lift_ι _ _

private theorem isCofinal_lowerIdealPoint (a : A) : IsCofinal (lowerIdealPoint a) := by
  let S := Set.Iic a
  let e : nerve S ≅ (lowerIdealSub a : SSet.{u}) :=
    NatIso.ofComponents (fun n ↦ Equiv.toIso
      { toFun := fun s ↦ ⟨s ⋙ setInclusionFunctor S, fun i ↦ (s.obj i).2⟩
        invFun := fun s ↦
          { obj := fun i ↦ ⟨s.1.obj i, s.2 i⟩
            map := fun f ↦ homOfLE (leOfHom (s.1.map f)) }
        left_inv := fun _ ↦
          ComposableArrows.ext (fun _ ↦ rfl) (by intros; apply Subsingleton.elim)
        right_inv := fun _ ↦ Subtype.ext
          (ComposableArrows.ext (fun _ ↦ rfl) (by intros; apply Subsingleton.elim)) })
      (fun _ ↦ by
        ext _
        exact Subtype.ext
          (ComposableArrows.ext (fun _ ↦ rfl) (by intros; apply Subsingleton.elim)))
  have ht := (isFinal_nerve_iff_nonempty_isTerminal (⊤ : Set.Iic a)).2 ⟨isTerminalTop⟩
  have h : IsCofinal (SSet.const (nerveEquiv.symm (⊤ : Set.Iic a)) : Δ[0] ⟶ nerve S) :=
    isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 ht.rightAnodyneExtensions_point)
  have hpoint : SSet.const (nerveEquiv.symm (⊤ : Set.Iic a)) ≫ e.hom = lowerIdealPoint a := by
    apply (cancel_mono (lowerIdealSub a).ι).1
    rw [lowerIdealPoint_ι]
    ext n s i
    rfl
  rw [← hpoint]
  exact IsCofinal.comp h (isCofinal_of_isIso e.hom)

/-! ### Preimage lower-ideal diagram of a left fibration `p : E ⟶ nerve A` -/

private abbrev preimageLowerIdeal {E : SSet.{u}} (p : E ⟶ nerve A) (a : A) : E.Subcomplex :=
  (lowerIdealSub a).preimage p

private theorem subcomplex_preimage_mono {E B : SSet.{u}} (p : E ⟶ B) {S T : B.Subcomplex}
    (h : S ≤ T) : S.preimage p ≤ T.preimage p :=
  fun n _ hx ↦ h n hx

private theorem preimageLowerIdeal_mono {E : SSet.{u}} (p : E ⟶ nerve A) :
    Monotone (preimageLowerIdeal p) :=
  fun _ _ h ↦ subcomplex_preimage_mono p (lowerIdealSub_mono h)

private theorem iSup_preimageLowerIdeal {E : SSet.{u}} (p : E ⟶ nerve A) :
    (⨆ a : A, preimageLowerIdeal p a) = ⊤ := by
  apply top_unique
  intro n x _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  have hx : p.app n x ∈ (⨆ a : A, lowerIdealSub a).obj n := by
    rw [iSup_lowerIdealSub]; trivial
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  exact hx

private def preimageProj {E B : SSet.{u}} (p : E ⟶ B) (S : B.Subcomplex) :
    (S.preimage p : SSet.{u}) ⟶ (S : SSet.{u}) :=
  Subcomplex.lift ((S.preimage p).ι ≫ p) (by
    intro n _ hy
    obtain ⟨x, rfl⟩ := hy
    exact x.2)

private theorem isPullback_preimage_ι {E B : SSet.{u}} (p : E ⟶ B) (S : B.Subcomplex) :
    IsPullback (S.preimage p).ι (preimageProj p S) p S.ι := by
  have hcomm : (S.preimage p).ι ≫ p = preimageProj p S ≫ S.ι := (Subcomplex.lift_ι _ _).symm
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (S.preimage p).ι (preimageProj p S) hcomm) fun s ↦ ?_)
  have hs_mem : ∀ n (z : s.pt.obj n), p.app n (s.fst.app n z) ∈ S.obj n := by
    intro n z
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) z
    change p.app n (s.fst.app n z) = (s.snd.app n z).1 at h
    rw [h]
    exact (s.snd.app n z).2
  let l : s.pt ⟶ (S.preimage p : SSet.{u}) := Subcomplex.lift s.fst (by
    intro n _ hy
    obtain ⟨z, rfl⟩ := hy
    exact hs_mem n z)
  have hl : l ≫ (S.preimage p).ι = s.fst := Subcomplex.lift_ι _ _
  refine ⟨l, hl, ?_, fun hm _ ↦ ?_⟩
  · apply (cancel_mono S.ι).1
    dsimp only [PullbackCone.mk_snd]
    rw [Category.assoc, ← hcomm, ← Category.assoc, hl, s.condition]
  · apply (cancel_mono (S.preimage p).ι).1
    dsimp only [PullbackCone.mk_fst] at hm
    rw [hm, hl]

/-- The diagram `a ↦ ((lowerIdealSub a).preimage p : SSet.{u})` on `A`. -/
private abbrev lowerIdealPreimageDiagram {E : SSet.{u}} (p : E ⟶ nerve A) : A ⥤ SSet.{u} :=
  subcomplexUnionDiagram (preimageLowerIdeal_mono p)

private abbrev lowerIdealPreimageCocone {E : SSet.{u}} (p : E ⟶ nerve A) :
    Cocone (lowerIdealPreimageDiagram p) :=
  subcomplexUnionCocone (preimageLowerIdeal_mono p)

private def isColimit_lowerIdealPreimageCocone [CategoryTheory.IsFiltered A]
    {E : SSet.{u}} (p : E ⟶ nerve A) :
    IsColimit (lowerIdealPreimageCocone p) :=
  isColimit_subcomplexUnionCocone (preimageLowerIdeal_mono p) (iSup_preimageLowerIdeal p)

/-- Restricted cocone over a filtered subposet `U ⊆ A`, with apex
`((downwardClosureSub U).preimage p : SSet.{u})`. -/
private def lowerIdealRestrictedCocone {E : SSet.{u}} (p : E ⟶ nerve A) (U : Set A) :
    Cocone (setInclusionFunctor U ⋙ lowerIdealPreimageDiagram p) where
  pt := ((downwardClosureSub U).preimage p : SSet.{u})
  ι :=
    { app := fun u ↦ Subcomplex.homOfLE
        (subcomplex_preimage_mono p (le_iSup (fun v : U ↦ lowerIdealSub v.1) u))
      naturality := fun _ _ _ ↦ by
        ext n x
        rfl }

private def isColimit_lowerIdealRestrictedCocone {E : SSet.{u}} (p : E ⟶ nerve A) (U : Set A)
    [CategoryTheory.IsFiltered U] :
    IsColimit (lowerIdealRestrictedCocone p U) := by
  let D : U → ((downwardClosureSub U).preimage p : SSet.{u}).Subcomplex :=
    fun u ↦ (preimageLowerIdeal p u.1).preimage ((downwardClosureSub U).preimage p).ι
  have hD : Monotone D := fun _ _ h ↦
    subcomplex_preimage_mono _ (preimageLowerIdeal_mono p h)
  have hUnion : (⨆ u : U, D u) = ⊤ := by
    apply top_unique
    intro n x _
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    have hx := x.2
    change p.app n x.1 ∈ (downwardClosureSub U).obj n at hx
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    exact hx
  let isoDiag : setInclusionFunctor U ⋙ lowerIdealPreimageDiagram p ≅
      subcomplexUnionDiagram hD :=
    NatIso.ofComponents (fun u ↦ NatIso.ofComponents (fun n ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨⟨x.1, subcomplex_preimage_mono p
          (le_iSup (fun v : U ↦ lowerIdealSub v.1) u) n x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ by ext _; rfl))
      (fun _ ↦ by ext _ _; rfl)
  have hcol := (IsColimit.precomposeHomEquiv isoDiag (subcomplexUnionCocone hD)).symm
    (isColimit_subcomplexUnionCocone hD hUnion)
  refine IsColimit.ofIsoColimit hcol (Cocone.ext (Iso.refl _) fun u ↦ ?_)
  ext n x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Comparing the colimit of `lowerIdealPreimageDiagram p ⋙ accessibleKanReplacement` over `U`
with its colimit over `A` yields `accessibleKanReplacement.map ((downwardClosureSub U).preimage p).ι`
up to isomorphism. -/
private theorem simplicialGeometricWeakEquivalences_downwardClosurePreimage_of_kanComparison
    [CategoryTheory.IsFiltered A] {E : SSet.{u}} (p : E ⟶ nerve A)
    (U : Set A) [CategoryTheory.IsFiltered U]
    (hComp : HasSimplicialHomotopyInverse
      (simplicialSubposetColimitComparison
        (accessibleKanReplacement.mapCocone (lowerIdealPreimageCocone p)) U)) :
    simplicialGeometricWeakEquivalences ((downwardClosureSub U).preimage p).ι := by
  let R := accessibleKanReplacement.{u}
  let F := lowerIdealPreimageDiagram p
  let cA := lowerIdealPreimageCocone p
  let cU := lowerIdealRestrictedCocone p U
  let hcU := isColimit_lowerIdealRestrictedCocone p U
  let hRU : IsColimit (R.mapCocone cU) := isColimitOfPreserves R hcU
  let hRU' : IsColimit
      ((Cocone.precompose (Functor.associator U.mono_coe.functor F R).inv).obj
        (R.mapCocone cU)) :=
    (IsColimit.precomposeInvEquiv (Functor.associator U.mono_coe.functor F R)
      (R.mapCocone cU)).2 hRU
  let eU : colimit (U.mono_coe.functor ⋙ (F ⋙ R)) ≅
      R.obj ((downwardClosureSub U).preimage p : SSet.{u}) :=
    (colimit.isColimit _).coconePointUniqueUpToIso hRU'
  have hfac : eU.inv ≫ simplicialSubposetColimitComparison (R.mapCocone cA) U =
      R.map ((downwardClosureSub U).preimage p).ι := by
    apply hRU'.hom_ext
    intro u
    rw [← Category.assoc]
    have hinv : ((Cocone.precompose (Functor.associator U.mono_coe.functor F R).inv).obj
        (R.mapCocone cU)).ι.app u ≫ eU.inv =
        colimit.ι (U.mono_coe.functor ⋙ (F ⋙ R)) u :=
      IsColimit.comp_coconePointUniqueUpToIso_inv (colimit.isColimit _) hRU' u
    rw [hinv, simplicialSubposetColimitComparison_ι]
    change R.map (cA.ι.app u.1) =
      (𝟙 _ ≫ R.map (cU.ι.app u)) ≫ R.map ((downwardClosureSub U).preimage p).ι
    rw [Category.id_comp, ← R.map_comp]
    congr 1
  have hRcomp : simplicialGeometricWeakEquivalences
      (simplicialSubposetColimitComparison (R.mapCocone cA) U) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hComp
  have hRmap : simplicialGeometricWeakEquivalences
      (R.map ((downwardClosureSub U).preimage p).ι) := by
    rw [← hfac]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso eU.inv) hRcomp
  have hnat : ((downwardClosureSub U).preimage p).ι ≫ accessibleKanReplacementUnit.app E =
      accessibleKanReplacementUnit.app _ ≫ R.map ((downwardClosureSub U).preimage p).ι :=
    accessibleKanReplacementUnit.naturality ((downwardClosureSub U).preimage p).ι
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have h1 := simplicialGeometricWeakEquivalences_accessibleKanReplacementUnit E
  have h2 := simplicialGeometricWeakEquivalences_accessibleKanReplacementUnit
    ((downwardClosureSub U).preimage p : SSet.{u})
  exact (simplicialGeometricWeakEquivalences.postcomp_iff _ _ h1).1
    (hnat ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ h2 hRmap)

end PosetLowerIdeals

/-! ## Section 3: Cardinality bound for nerves of `τ`-small posets -/

section PosetNerveSmallness

/-- For an uncountable regular cardinal `τ` and a `τ`-small poset `U`, the nerve
`nerve U` is `τ`-small (has fewer than `τ` nondegenerate simplices). -/
private theorem isKappaSmall_nerve_of_hasCardinalLT {U : Type u} [PartialOrder U]
    {τ : Cardinal.{u}} [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ)
    (hU : HasCardinalLT U τ) : IsKappaSmall (nerve U) τ := by
  have hU_lt : Cardinal.mk U < τ := by
    simpa [HasCardinalLT] using hU
  have hpow : ∀ n : ℕ, Cardinal.mk (Fin n → U) < τ := by
    intro n
    induction n with
    | zero =>
      rw [Cardinal.mk_eq_one (Fin 0 → U)]
      exact Cardinal.one_lt_aleph0.trans hτ
    | succ n ih =>
      let e : (Fin (n + 1) → U) ≃ U × (Fin n → U) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun p ↦ Fin.cases p.1 p.2
          left_inv := fun f ↦ by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt hτ.le hU_lt ih
  have hdeg (n : ℕ) : Cardinal.mk ((nerve U) _⦋n⦌) < τ := by
    have hinj : Function.Injective (fun (s : (nerve U) _⦋n⦌) (i : Fin (n + 1)) ↦ s.obj i) :=
      fun _ _ h ↦ ComposableArrows.ext (fun i ↦ congrFun h i) (by intros; apply Subsingleton.elim)
    exact (Cardinal.mk_le_of_injective hinj).trans_lt (hpow (n + 1))
  have hsum : Cardinal.mk (Σ n : ULift.{u} ℕ, (nerve U) _⦋n.down⦌) < τ := by
    rw [Cardinal.mk_sigma]
    have hN : Cardinal.mk (ULift.{u} ℕ) < τ := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact hτ
    exact Cardinal.sum_lt_of_isRegular (Fact.out : τ.IsRegular) hN (fun n ↦ hdeg n.down)
  have hinjN : Function.Injective
      (fun x : (nerve U).N ↦
        (⟨ULift.up x.dim, x.simplex⟩ : Σ n : ULift.{u} ℕ, (nerve U) _⦋n.down⦌)) := by
    intro x y h
    obtain ⟨n, ⟨x, hx⟩, rfl⟩ := x.mk_surjective
    obtain ⟨m, ⟨y, hy⟩, rfl⟩ := y.mk_surjective
    simp only [Sigma.mk.inj_iff] at h
    rcases h with ⟨hnm, hxy⟩
    have hnm' : n = m := congrArg ULift.down hnm
    subst hnm'
    have hxy' : x = y := eq_of_heq hxy
    subst hxy'
    rfl
  rw [IsKappaSmall, HasCardinalLT]
  simpa only [Cardinal.lift_id] using (Cardinal.mk_le_of_injective hinjN).trans_lt hsum

end PosetNerveSmallness

/-! ## Section 4: Shrinking pointed-spaces pullbacks and fiber identification -/

section PointedPullbackFibers

private abbrev liftU := SSet.uliftFunctor.{u + 1, u}

private instance small_liftU (X : SSet.{u}) : FunctorToTypes.Small.{u} (liftU.obj X) :=
  fun _ ↦ small_of_injective ULift.down_injective

private instance : PreservesFiniteLimits liftU.{u} := by
  unfold liftU SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

/-- Self-contained shrink-and-lift isomorphism for degreewise `u`-small `X : SSet.{u + 1}`. -/
private def shrinkLiftIso (X : SSet.{u + 1}) [FunctorToTypes.Small.{u} X] :
    liftU.obj (FunctorToTypes.shrink.{u} X) ≅ X :=
  NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (equivShrink.{u} (X.obj d)).symm).toIso)
    (fun f ↦ by
      ext ⟨x⟩
      exact (equivShrink.{u} _).symm_apply_apply _)

private theorem shrinkLiftIso_naturality {X Y : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} X] [FunctorToTypes.Small.{u} Y] (f : X ⟶ Y) :
    liftU.map (FunctorToTypes.shrinkMap.{u} f) ≫ (shrinkLiftIso Y).hom =
      (shrinkLiftIso X).hom ≫ f := by
  ext d ⟨x⟩
  exact (equivShrink.{u} (Y.obj d)).symm_apply_apply _

/-- Canonical isomorphism between the degreewise shrink of `uliftFunctor.obj X` and `X`. -/
private def uliftShrinkIso (X : SSet.{u}) :
    FunctorToTypes.shrink.{u} (liftU.obj X) ≅ X :=
  NatIso.ofComponents (fun d ↦
    ((equivShrink.{u} ((liftU.obj X).obj d)).symm.trans Equiv.ulift).toIso)
    (fun f ↦ by
      ext x
      exact congrArg ULift.down
        (Equiv.symm_apply_apply (equivShrink.{u} _) ((liftU.obj X).map f ((equivShrink.{u} _).symm x))))

private theorem liftU_uliftShrinkIso_hom (X : SSet.{u}) :
    liftU.map (uliftShrinkIso X).hom = (shrinkLiftIso (liftU.obj X)).hom := by
  ext d ⟨x⟩
  rfl

private theorem small_pointedPullback_of_small {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (b : K ⟶ spaces.{u}) :
    FunctorToTypes.Small.{u} (pullback pointedSpacesProjection b) := fun d ↦ by
  let : Small.{u} ((pullback b pointedSpacesProjection).obj d) :=
    small_pointedSpacesPullback_degree b d
  exact small_of_injective (((pullbackSymmetry pointedSpacesProjection b).app d).toEquiv.injective)

private theorem rightFibrations_of_ulift {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations (liftU.map p)) : rightFibrations p := by
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  rintro _ _ _ @⟨n, i, hi⟩
  let j := (SSet.horn.{u} (n + 1) i).ι
  let a := uliftHornIso.{u, u + 1} (n + 1) i
  let b := uliftStdIso.{u, u + 1} ⦋n + 1⦌
  let e : Arrow.mk (liftU.map j) ≅ Arrow.mk Λ[n + 1, i].ι :=
    Arrow.isoMk a b (uliftHornIso_ι (n + 1) i).symm
  have h := (HasLiftingProperty.iff_of_arrow_iso_left e (liftU.map p)).2
    (hp _ (rightHornInclusions.intro i hi))
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l⟩ := (h.sq_hasLift (sq.map liftU)).exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage l.l, ?_, ?_⟩
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_left
  · apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_right

private theorem leftFibrations_of_ulift {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations (liftU.map p)) : leftFibrations p := by
  rw [leftFibrations_iff_op_rightFibrations] at hp ⊢
  exact rightFibrations_of_ulift (p := opFunctor.map p) hp

private theorem simplicialGeometricWeakEquivalences_of_pullback_cofinal
    {E B S : SSet.{u}} (p : E ⟶ B) (hp : leftFibrations p)
    {s : S ⟶ B} (hs : IsCofinal s) :
    simplicialGeometricWeakEquivalences (pullback.fst p s) := by
  apply simplicialGeometricWeakEquivalences_of_isCofinal
  exact IsCofinal.of_isPullback_isSmooth (IsPullback.of_hasPullback p s).flip hs
    (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations p).2 hp))

/-- Isomorphism of pullbacks induced by isomorphisms on the legs and base. -/
private def pullbackIsoOfIso {X Y Z X' Y' Z' : SSet.{u}}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (hf : f ≫ eZ.hom = eX.hom ≫ f') (hg : g ≫ eZ.hom = eY.hom ≫ g') :
    pullback f g ≅ pullback f' g' :=
  { hom := pullback.map f g f' g' eX.hom eY.hom eZ.hom hf hg
    inv := pullback.map f' g' f g eX.inv eY.inv eZ.inv
      (by rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc])
      (by rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc])
    hom_inv_id := by
      apply pullback.hom_ext <;> simp [pullback.map]
    inv_hom_id := by
      apply pullback.hom_ext <;> simp [pullback.map] }

private theorem pullbackIsoOfIso_hom_fst {X Y Z X' Y' Z' : SSet.{u}}
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (hf : f ≫ eZ.hom = eX.hom ≫ f') (hg : g ≫ eZ.hom = eY.hom ≫ g') :
    (pullbackIsoOfIso eX eY eZ hf hg).hom ≫ pullback.fst f' g' =
      pullback.fst f g ≫ eX.hom :=
  pullback.lift_fst _ _ _

private theorem isCardinalFiltered_of_upperBounds_local {I : Type u} [Preorder I]
    {τ : Cardinal.{u}} [Fact τ.IsRegular]
    (h : ∀ {J : Type u} (f : J → I), HasCardinalLT J τ → ∃ b : I, ∀ j, f j ≤ b) :
    IsCardinalFiltered I τ where
  nonempty_cocone F hF := by
    obtain ⟨i, hi⟩ := h F.obj (hasCardinalLT_of_hasCardinalLT_arrow hF)
    exact ⟨{ pt := i, ι.app a := homOfLE (hi a) }⟩

/-- Along any covariant zigzag of left fibrations over `S`, the fibers over a point `v`
are isomorphic in `KanHomotopyCategory`. -/
private theorem zigzag_fiber_kanIso {S : SSet.{u}} [S.Quasicategory]
    {P Q : Over S} (h : LeftFibrationCovariantZigzag P Q) (v : (Δ[0] : SSet.{u}) ⟶ S) :
    Nonempty (toKanHomotopyCategory.obj (pullback P.hom v) ≅
      toKanHomotopyCategory.obj (pullback Q.hom v)) := by
  induction h with
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ih.map Iso.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some ≪≫ ih₂.some⟩
  | rel X Y hrel =>
    obtain ⟨hX, hY, f, hf⟩ := hrel
    have hgeo := simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences
      f hX hY hf v
    have hiso : IsIso (toKanHomotopyCategory.map (((Over.pullback v).map f).left)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hgeo
    exact ⟨asIso (toKanHomotopyCategory.map (((Over.pullback v).map f).left))⟩

/-- `uliftFunctor` commutes with `HigherToposTheory.rightMappingSpace`. -/
private def uliftRightMappingSpaceIso {C : SSet.{u}} (c d : C _⦋0⦌) :
    liftU.obj (HigherToposTheory.rightMappingSpace c d) ≅
      @HigherToposTheory.rightMappingSpace (liftU.obj C) (ULift.up c) (ULift.up d) := by
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let stdIso (k : SimplexCategory) : liftU.obj (stdSimplex.obj k) ≅ stdSimplex.obj k :=
    uliftStdIso.{u, u + 1} k
  have hstd_nat {k m : SimplexCategory} (α : k ⟶ m) :
      liftU.map (stdSimplex.map α) ≫ (stdIso m).hom = (stdIso k).hom ≫ stdSimplex.map α := by
    ext r x; rfl
  have hconst_lift (k : SimplexCategory) (z : C _⦋0⦌) :
      liftU.map (SSet.const z : stdSimplex.obj k ⟶ C) =
        (stdIso k).hom ≫ SSet.const (ULift.up z : (liftU.obj C) _⦋0⦌) := by
    ext r _; rfl
  let c' : (liftU.obj C) _⦋0⦌ := ULift.up c
  let d' : (liftU.obj C) _⦋0⦌ := ULift.up d
  let mid (n : ℕ) :
      { a : (Δ[n + 1] : SSet.{u}) ⟶ C //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const c ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ a = SSet.const d } ≃
      { b : (Δ[n + 1] : SSet.{u + 1}) ⟶ liftU.obj C //
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫ b = SSet.const c' ∧
        stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ b = SSet.const d' } :=
    { toFun := fun ⟨a, h1, h2⟩ ↦
        ⟨(stdIso ⦋n + 1⦌).inv ≫ liftU.map a,
          by
            have hinv : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ≫
                (stdIso ⦋n + 1⦌).inv =
                (stdIso ⦋n⦌).inv ≫ liftU.map (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)) := by
              rw [Iso.comp_inv_eq, Category.assoc]
              exact (congrArg ((stdIso ⦋n⦌).inv ≫ ·) (hstd_nat (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌))).trans
                (Iso.inv_hom_id_assoc _ _) |>.symm
            rw [← Category.assoc, hinv, Category.assoc, ← liftU.map_comp, h1, hconst_lift,
              Iso.inv_hom_id_assoc],
          by
            have hinv : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫
                (stdIso ⦋n + 1⦌).inv =
                (stdIso ⦋0⦌).inv ≫ liftU.map (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)) := by
              rw [Iso.comp_inv_eq, Category.assoc]
              exact (congrArg ((stdIso ⦋0⦌).inv ≫ ·) (hstd_nat (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌))).trans
                (Iso.inv_hom_id_assoc _ _) |>.symm
            rw [← Category.assoc, hinv, Category.assoc, ← liftU.map_comp, h2, hconst_lift,
              Iso.inv_hom_id_assoc]⟩
      invFun := fun ⟨b, h1, h2⟩ ↦
        ⟨ff.preimage ((stdIso ⦋n + 1⦌).hom ≫ b),
          by
            apply ff.map_injective
            change liftU.map (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)) ≫
                liftU.map (ff.preimage ((stdIso ⦋n + 1⦌).hom ≫ b)) = liftU.map (SSet.const c)
            rw [ff.map_preimage, ← Category.assoc]
            exact (congrArg (· ≫ b) (hstd_nat (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌))).trans
              ((Category.assoc _ _ _).trans ((congrArg ((stdIso ⦋n⦌).hom ≫ ·) h1).trans
                (hconst_lift ⦋n⦌ c).symm)),
          by
            apply ff.map_injective
            change liftU.map (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)) ≫
                liftU.map (ff.preimage ((stdIso ⦋n + 1⦌).hom ≫ b)) = liftU.map (SSet.const d)
            rw [ff.map_preimage, ← Category.assoc]
            exact (congrArg (· ≫ b) (hstd_nat (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌))).trans
              ((Category.assoc _ _ _).trans ((congrArg ((stdIso ⦋0⦌).hom ≫ ·) h2).trans
                (hconst_lift ⦋0⦌ d).symm))⟩
      left_inv := fun ⟨a, _, _⟩ ↦ Subtype.ext (by
        apply ff.map_injective
        rw [ff.map_preimage, Iso.hom_inv_id_assoc])
      right_inv := fun ⟨b, _, _⟩ ↦ Subtype.ext (by
        change (stdIso ⦋n + 1⦌).inv ≫ liftU.map (ff.preimage ((stdIso ⦋n + 1⦌).hom ≫ b)) = b
        rw [ff.map_preimage, Iso.inv_hom_id_assoc]) }
  let toStd (n : ℕ) :
      (liftU.obj (HigherToposTheory.rightMappingSpace c d)) _⦋n⦌ ≃
        (@HigherToposTheory.rightMappingSpace (liftU.obj C) c' d') _⦋n⦌ :=
    Equiv.ulift.trans <|
      SSet.yonedaEquiv.symm.trans <|
        (rightMappingSpaceStdSimplexEquiv c d n).trans <|
          (mid n).trans <|
            (rightMappingSpaceStdSimplexEquiv c' d' n).symm.trans SSet.yonedaEquiv
  refine NatIso.ofComponents (fun n ↦ (toStd n.unop.len).toIso) ?_
  rintro ⟨n⟩ ⟨m⟩ f
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  apply SSet.yonedaEquiv.symm.injective
  apply (rightMappingSpaceStdSimplexEquiv c' d' m.len).injective
  apply Subtype.ext
  have hnat_u (g : (Δ[n.len] : SSet.{u}) ⟶ HigherToposTheory.rightMappingSpace c d) :
      (rightMappingSpaceStdSimplexEquiv c d m.len (stdSimplex.map f.unop ≫ g)).val =
        ((simplicialJoinStdIso.{u} m.len 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso.{u} n.len 0).hom) ≫
            (rightMappingSpaceStdSimplexEquiv c d n.len g).val := by
    rw [rightMappingSpaceStdSimplexEquiv_val, rightMappingSpaceStdSimplexEquiv_val,
      simplicialOvercategoryFiberHomEquiv_naturality]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hnat_u1 (g : (Δ[n.len] : SSet.{u + 1}) ⟶
      @HigherToposTheory.rightMappingSpace (liftU.obj C) c' d') :
      (rightMappingSpaceStdSimplexEquiv c' d' m.len (stdSimplex.map f.unop ≫ g)).val =
        ((simplicialJoinStdIso.{u + 1} m.len 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          (simplicialJoinStdIso.{u + 1} n.len 0).hom) ≫
            (rightMappingSpaceStdSimplexEquiv c' d' n.len g).val := by
    rw [rightMappingSpaceStdSimplexEquiv_val, rightMappingSpaceStdSimplexEquiv_val,
      simplicialOvercategoryFiberHomEquiv_naturality]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hsymm_map_u (y : (HigherToposTheory.rightMappingSpace c d) _⦋n.len⦌) :
      SSet.yonedaEquiv.symm ((HigherToposTheory.rightMappingSpace c d).map f y) =
        stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm y := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro s
    change (HigherToposTheory.rightMappingSpace c d).map s.down.op
        ((HigherToposTheory.rightMappingSpace c d).map f y) =
      (HigherToposTheory.rightMappingSpace c d).map (f ≫ s.down.op) y
    rw [Functor.map_comp]
    rfl
  have hsymm_map_u1 (y : (@HigherToposTheory.rightMappingSpace (liftU.obj C) c' d') _⦋n.len⦌) :
      SSet.yonedaEquiv.symm ((@HigherToposTheory.rightMappingSpace (liftU.obj C) c' d').map f y) =
        stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm y := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro s
    change (@HigherToposTheory.rightMappingSpace (liftU.obj C) c' d').map s.down.op
        ((@HigherToposTheory.rightMappingSpace (liftU.obj C) c' d').map f y) =
      (@HigherToposTheory.rightMappingSpace (liftU.obj C) c' d').map (f ≫ s.down.op) y
    rw [Functor.map_comp]
    rfl
  have htoStd (k : ℕ) (z : (HigherToposTheory.rightMappingSpace c d) _⦋k⦌) :
      (rightMappingSpaceStdSimplexEquiv c' d' k
          (SSet.yonedaEquiv.symm (toStd k (ULift.up z)))).val =
        (stdIso ⦋k + 1⦌).inv ≫
          liftU.map (rightMappingSpaceStdSimplexEquiv c d k (SSet.yonedaEquiv.symm z)).val := by
    change (rightMappingSpaceStdSimplexEquiv c' d' k
        (SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((rightMappingSpaceStdSimplexEquiv c' d' k).symm
          (mid k (rightMappingSpaceStdSimplexEquiv c d k (SSet.yonedaEquiv.symm z))))))).val = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  change (rightMappingSpaceStdSimplexEquiv c' d' m.len
      (SSet.yonedaEquiv.symm (toStd m.len
        (ULift.up ((HigherToposTheory.rightMappingSpace c d).map f x))))).val =
    (rightMappingSpaceStdSimplexEquiv c' d' m.len
      (SSet.yonedaEquiv.symm ((@HigherToposTheory.rightMappingSpace (liftU.obj C) c' d').map f
        (toStd n.len (ULift.up x))))).val
  have hu := simplicialJoinStdIso_naturality.{u} f.unop (𝟙 ⦋0⦌)
  have hu1 := simplicialJoinStdIso_naturality.{u + 1} f.unop (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at hu hu1
  have h1 : (simplicialJoinStdIso.{u} m.len 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} n.len 0).hom =
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f.unop (𝟙 ⦋0⦌)) := by
    rw [hu, Iso.inv_hom_id_assoc]
  have h2 : (simplicialJoinStdIso.{u + 1} m.len 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.map f.unop ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        (simplicialJoinStdIso.{u + 1} n.len 0).hom =
      stdSimplex.map (AugmentedSimplexCategory.tensorHomOf f.unop (𝟙 ⦋0⦌)) := by
    rw [hu1, Iso.inv_hom_id_assoc]
  rw [hsymm_map_u1, hnat_u1, htoStd m.len, htoStd n.len, hsymm_map_u, hnat_u,
    h1, h2, liftU.map_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ liftU.map
    (rightMappingSpaceStdSimplexEquiv c d n.len (SSet.yonedaEquiv.symm x)).val) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, ← hstd_nat, Category.assoc]
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (stdIso ⦋n.len + 1⦌).hom_inv_id.symm)

/-- In any quasicategory `C`, `HigherToposTheory.rightMappingSpace x y` and
`leftMappingSpace x y` are isomorphic in `KanHomotopyCategory`. -/
private theorem rightMappingSpace_iso_leftMappingSpace {C : SSet.{u}} [C.Quasicategory]
    (x y : C _⦋0⦌) :
    Nonempty (toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y) ≅
      toKanHomotopyCategory.obj (leftMappingSpace x y)) := by
  have hr : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y))
  have hl : IsIso (toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y))
  exact ⟨toKanHomotopyCategory.mapIso (rightMappingSpaceIso x y) ≪≫
    asIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)) ≪≫
    (asIso (toKanHomotopyCategory.map (leftMappingSpaceToCylinderFiber x y))).symm⟩

/-- For a quasicategory `C` and vertices `c, d : C _⦋0⦌`, the fiber of `pointedSpacesProjection`
over `(evalAtVertex (op c) spaces.{u}) (printedYonedaVertex d)` is isomorphic in the Kan
homotopy category to `liftU.obj (HigherToposTheory.rightMappingSpace c d)`. -/
private theorem pointedFiber_yoneda_kanIso {C : SSet.{u}} [C.Quasicategory]
    (c d : C _⦋0⦌) :
    Nonempty (toKanHomotopyCategory.{u + 1}.obj (liftU.obj (HigherToposTheory.rightMappingSpace c d)) ≅
      toKanHomotopyCategory.{u + 1}.obj
        (pullback pointedSpacesProjection
          ((SSet.const (printedYonedaVertex d) : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C) ≫
            evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}))) := by
  let j := printedYonedaEmbedding C
  let ev := evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}
  let v : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C := SSet.const (printedYonedaVertex d)
  let P := Over.mk (simplicialUndercategoryProjection
    (SSet.const (printedYonedaVertex c) : Δ[0] ⟶ printedPresheaves C))
  let D := Over.mk (pullback.snd pointedSpacesProjection ev)
  have hFib := zigzag_fiber_kanIso (printedYonedaEvaluation_corepresentable c) v
  let eD : pullback D.hom v ≅ pullback pointedSpacesProjection (v ≫ ev) :=
    pullbackLeftPullbackSndIso pointedSpacesProjection ev v
  let eP : pullback P.hom v ≅
      leftMappingSpace (printedYonedaVertex c) (printedYonedaVertex d) :=
    simplicialUndercategoryPointFiberIsoLeftMappingSpace
      (printedYonedaVertex c) (printedYonedaVertex d)
  have hRL := rightMappingSpace_iso_leftMappingSpace
    (printedYonedaVertex c) (printedYonedaVertex d)
  have hYon : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap j (ULift.up c) (ULift.up d)) :=
    printedYonedaRightMappingSpaceMap_geometric (A := C) (ULift.up c) (ULift.up d)
  have hYonIso : IsIso (toKanHomotopyCategory.map
      (HigherToposTheory.rightMappingSpaceMap j (ULift.up c) (ULift.up d))) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hYon
  let eULift := uliftRightMappingSpaceIso c d
  exact ⟨toKanHomotopyCategory.mapIso eULift ≪≫
    asIso (toKanHomotopyCategory.map
      (HigherToposTheory.rightMappingSpaceMap j (ULift.up c) (ULift.up d))) ≪≫
    hRL.some ≪≫
    toKanHomotopyCategory.mapIso eP.symm ≪≫
    hFib.some ≪≫
    toKanHomotopyCategory.mapIso eD⟩

end PointedPullbackFibers

/-! ## Section 5: HTT Lemma 5.4.3.3 -/

section Lemma5433

/-- **HTT Lemma 5.4.3.3** (poset case): For a `τ`-filtered poset `A`, there is a
`τ`-small filtered subposet `U ⊆ A` whose restricted cone is still a colimit diagram. -/
private theorem exists_smallFilteredSubposet_colimit_of_filteredYoneda
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)))
    {A : Type u} [PartialOrder A] [IsCardinalFiltered A τ]
    (p : nerve A ⟶ C)
    (pBar : simplicialRightCone (liftU.obj (nerve A)) ⟶ printedPresheaves C)
    (hp : simplicialRightConeDiagram.app (liftU.obj (nerve A)) ≫ pBar =
      liftU.map p ≫ printedYonedaEmbedding C)
    (hpColim : IsColimitDiagram pBar) :
    ∃ (U : Set A), HasCardinalLT U τ ∧ CategoryTheory.IsFiltered U ∧
      IsColimitDiagram (simplicialRightConeFunctor.map
        (liftU.map (nerveMap (setInclusionFunctor U))) ≫ pBar) := by
  let : CategoryTheory.IsFiltered A := isFiltered_of_isCardinalFiltered A τ
  let NA := liftU.obj (nerve A)
  let ev (c : C _⦋0⦌) : printedPresheaves C ⟶ spaces.{u} :=
    evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u}
  let qBar (c : C _⦋0⦌) : simplicialRightCone NA ⟶ spaces.{u} := pBar ≫ ev c
  let q (c : C _⦋0⦌) : NA ⟶ spaces.{u} := simplicialRightConeDiagram.app NA ≫ qBar c
  let E (c : C _⦋0⦌) : SSet.{u + 1} := pullback pointedSpacesProjection (q c)
  let : ∀ c, FunctorToTypes.Small.{u} (E c) := fun c ↦ small_pointedPullback_of_small (q c)
  let E' (c : C _⦋0⦌) : SSet.{u} := FunctorToTypes.shrink.{u} (E c)
  let π' (c : C _⦋0⦌) : E' c ⟶ nerve A :=
    FunctorToTypes.shrinkMap.{u} (pullback.snd pointedSpacesProjection (q c)) ≫
      (uliftShrinkIso (nerve A)).hom
  have hπ'_lift (c : C _⦋0⦌) :
      liftU.map (π' c) = (shrinkLiftIso (E c)).hom ≫
        pullback.snd pointedSpacesProjection (q c) := by
    rw [liftU.map_comp, liftU_uliftShrinkIso_hom]
    exact shrinkLiftIso_naturality (pullback.snd pointedSpacesProjection (q c))
  have hπ'_left (c : C _⦋0⦌) : leftFibrations (π' c) := by
    apply leftFibrations_of_ulift
    rw [hπ'_lift c]
    exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso _)
      (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection)
  let F (c : C _⦋0⦌) : A ⥤ SSet.{u} :=
    lowerIdealPreimageDiagram (π' c) ⋙ accessibleKanReplacement.{u}
  let coc (c : C _⦋0⦌) : Cocone (F c) :=
    accessibleKanReplacement.mapCocone (lowerIdealPreimageCocone (π' c))
  have hcoc (c : C _⦋0⦌) : IsColimit (coc c) :=
    isColimitOfPreserves accessibleKanReplacement (isColimit_lowerIdealPreimageCocone (π' c))
  have hKan (c : C _⦋0⦌) (a : A) : ((F c).obj a).KanComplex :=
    kanComplex_accessibleKanReplacement _
  have hB : HasCardinalLT (C _⦋0⦌) τ :=
    hC.of_injective (fun x : C _⦋0⦌ ↦ SSet.N.mk x (by rw [SSet.nonDegenerate_zero]; trivial))
      (fun _ _ h ↦ (SSet.S.ext_iff _ _).1 (congrArg (fun z : C.N ↦ z.toS) h))
  have hModel (c : C _⦋0⦌) (a : A) :
      ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
        ∃ f : M ⟶ (F c).obj a, HasSimplicialHomotopyInverse f := by
    let : ((F c).obj a).KanComplex := hKan c a
    let η := accessibleKanReplacementUnit.app (preimageLowerIdeal (π' c) a : SSet.{u})
    let p_a := preimageProj (π' c) (lowerIdealSub a)
    have hp_a : leftFibrations p_a :=
      leftFibrations.of_isPullback (isPullback_preimage_ι (π' c) (lowerIdealSub a)) (hπ'_left c)
    have hfib_to_ideal : simplicialGeometricWeakEquivalences
        (pullback.fst p_a (lowerIdealPoint a)) :=
      simplicialGeometricWeakEquivalences_of_pullback_cofinal p_a hp_a (isCofinal_lowerIdealPoint a)
    let pb_a : IsPullback (pullback.fst p_a (lowerIdealPoint a) ≫ (preimageLowerIdeal (π' c) a).ι)
        (pullback.snd p_a (lowerIdealPoint a)) (π' c) (SSet.const (nerveEquiv.symm a)) := by
      have h := (IsPullback.of_hasPullback p_a (lowerIdealPoint a)).paste_horiz
        (isPullback_preimage_ι (π' c) (lowerIdealSub a))
      rwa [lowerIdealPoint_ι] at h
    let e_fib : pullback p_a (lowerIdealPoint a) ≅
        pullback (π' c) (SSet.const (nerveEquiv.symm a)) := pb_a.isoPullback
    let e_lift1 : liftU.obj (pullback (π' c) (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve A)) ≅
        pullback (liftU.map (π' c)) (liftU.map (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve A)) :=
      PreservesPullback.iso liftU (π' c) (SSet.const (nerveEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ nerve A)
    have hconst : liftU.map (SSet.const (nerveEquiv.symm a) : Δ[0] ⟶ nerve A) =
        (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
          SSet.const (ULift.up (nerveEquiv.symm a) : NA _⦋0⦌) := by
      ext d _; rfl
    have hq_val : SSet.const (ULift.up (nerveEquiv.symm a) : NA _⦋0⦌) ≫ q c =
        (SSet.const (printedYonedaVertex (p.app (op ⦋0⦌) (nerveEquiv.symm a))) :
          (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C) ≫ ev c := by
      dsimp only [q, qBar, NA]
      rw [← Category.assoc (simplicialRightConeDiagram.app _) pBar (ev c), hp,
        ← Category.assoc, ← Category.assoc]
      congr 1
      have h1 : (SSet.const (ULift.up (nerveEquiv.symm a)) :
            (Δ[0] : SSet.{u + 1}) ⟶ liftU.obj (nerve A)) ≫ liftU.map p =
          SSet.const (ULift.up (p.app (op ⦋0⦌) (nerveEquiv.symm a))) :=
        SSet.const_comp _ _
      have h2 : (SSet.const (ULift.up (p.app (op ⦋0⦌) (nerveEquiv.symm a))) :
            (Δ[0] : SSet.{u + 1}) ⟶ liftU.obj C) ≫ printedYonedaEmbedding C =
          SSet.const (printedYonedaVertex (p.app (op ⦋0⦌) (nerveEquiv.symm a))) :=
        SSet.const_comp _ _
      exact (congrArg (· ≫ printedYonedaEmbedding C) h1).trans h2
    let e_lift2 : pullback (liftU.map (π' c)) (liftU.map (SSet.const (nerveEquiv.symm a))) ≅
        pullback (pullback.snd pointedSpacesProjection (q c))
          (SSet.const (ULift.up (nerveEquiv.symm a) : NA _⦋0⦌)) :=
      pullbackIsoOfIso (shrinkLiftIso (E c)) (uliftStdIso.{u, u + 1} ⦋0⦌) (Iso.refl NA)
        (by rw [Iso.refl_hom, Category.comp_id, hπ'_lift c])
        (by rw [Iso.refl_hom, Category.comp_id, hconst])
    let e_lift3 : pullback (pullback.snd pointedSpacesProjection (q c))
          (SSet.const (ULift.up (nerveEquiv.symm a) : NA _⦋0⦌)) ≅
        pullback pointedSpacesProjection
          ((SSet.const (printedYonedaVertex (p.app (op ⦋0⦌) (nerveEquiv.symm a))) :
            (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C) ≫ ev c) :=
      pullbackLeftPullbackSndIso pointedSpacesProjection (q c) _ ≪≫
        pullback.congrHom rfl hq_val
    have hstep_iso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (liftU.map (pullback.fst p_a (lowerIdealPoint a) ≫ η))) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
          (simplicialGeometricWeakEquivalences.comp_mem _ _ hfib_to_ideal
            (simplicialGeometricWeakEquivalences_accessibleKanReplacementUnit _)))
    let e_large : toKanHomotopyCategory.{u + 1}.obj
          (liftU.obj (HigherToposTheory.rightMappingSpace c (p.app (op ⦋0⦌) (nerveEquiv.symm a)))) ≅
        toKanHomotopyCategory.{u + 1}.obj (liftU.obj ((F c).obj a)) :=
      (pointedFiber_yoneda_kanIso c (p.app (op ⦋0⦌) (nerveEquiv.symm a))).some ≪≫
        toKanHomotopyCategory.mapIso (e_lift1 ≪≫ e_lift2 ≪≫ e_lift3).symm ≪≫
        toKanHomotopyCategory.mapIso (liftU.mapIso e_fib.symm) ≪≫
        (@asIso _ _ _ _ _ hstep_iso)
    obtain ⟨M, hMKan, hMsmall, ⟨eM⟩⟩ := hMap c (p.app (op ⦋0⦌) (nerveEquiv.symm a))
    let : (HigherToposTheory.rightMappingSpace c (p.app (op ⦋0⦌) (nerveEquiv.symm a))).KanComplex :=
      kanComplex_simplicialOvercategoryFiber _ _
    obtain ⟨fM, hfM⟩ :=
      surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory eM.hom
    have hfM_geo : simplicialGeometricWeakEquivalences fM :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map fM).2
        (hfM.symm ▸ inferInstance)
    have hfM_lift : IsIso (toKanHomotopyCategory.{u + 1}.map (liftU.map fM)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff fM).2 hfM_geo)
    let hM_large : toKanHomotopyCategory.{u + 1}.obj (liftU.obj M) ≅
        toKanHomotopyCategory.{u + 1}.obj (liftU.obj ((F c).obj a)) :=
      (@asIso _ _ _ _ _ hfM_lift) ≪≫ e_large
    let : (liftU.obj ((F c).obj a)).KanComplex :=
      (kanComplex_ulift_iff ((F c).obj a)).2 (hKan c a)
    obtain ⟨gLift, hgLift⟩ :=
      surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory hM_large.hom
    let g : M ⟶ (F c).obj a := fullyFaithfulSSetULift.{u, u + 1}.preimage gLift
    have hg_lift : liftU.map g = gLift := fullyFaithfulSSetULift.{u, u + 1}.map_preimage gLift
    have hg_geo : simplicialGeometricWeakEquivalences g :=
      (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff g).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
          (hg_lift ▸ hgLift.symm ▸ inferInstance))
    exact ⟨M, hMKan, hMsmall, g,
      (isIso_toKanHomotopyCategory_map_iff_of_kan g).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).1 hg_geo)⟩
  obtain ⟨U, _, hUsize, hUfilt, hUcomp⟩ :=
    exists_smallFilteredSubposet_simultaneousKanColimits hκ hκτ hB F coc hcoc hKan hModel ∅
      (by
        rw [HasCardinalLT, Cardinal.mk_eq_zero, Cardinal.lift_zero, Cardinal.lift_id]
        exact Cardinal.aleph0_pos.trans (hκ.trans hκτ))
  refine ⟨U, hUsize, hUfilt, ?_⟩
  let iU : nerve U ⟶ nerve A := nerveMap (setInclusionFunctor U)
  let NU := liftU.obj (nerve U)
  let cU := simplicialRightConeFunctor.map (liftU.map iU) ≫ pBar
  have hqBar_all (s : (liftU.obj C.op) _⦋0⦌) :
      IsColimitDiagram (pBar ≫ evalAtVertex s spaces.{u}) := by
    have hEx (t : (liftU.obj C.op) _⦋0⦌) :
        ∃ c' : simplicialRightCone NA ⟶ spaces.{u},
          simplicialRightConeDiagram.app NA ≫ c' =
            (simplicialRightConeDiagram.app NA ≫ pBar) ≫ evalAtVertex t spaces.{u} ∧
          IsColimitDiagram c' := by
      obtain ⟨c', hbase, hcol⟩ :=
        exists_colimitDiagram_spaces (K := NA) ((simplicialRightConeDiagram.app NA ≫ pBar) ≫
          evalAtVertex t spaces.{u})
      exact ⟨c', hbase, hcol⟩
    exact (isColimitDiagram_functorSimplicialSet_iff pBar hEx).1 hpColim s
  have hpointwise (s : (liftU.obj C.op) _⦋0⦌) :
      IsColimitDiagram (cU ≫ evalAtVertex s spaces.{u}) := by
    obtain ⟨s, rfl⟩ := ULift.up_surjective s
    obtain ⟨c, rfl⟩ := SSet.opObjEquiv.symm.surjective s
    change IsColimitDiagram (simplicialRightConeFunctor.map (liftU.map iU) ≫ qBar c)
    apply isColimitDiagram_of_geometric_pointedBaseInclusion
    let qBarU := simplicialRightConeFunctor.map (liftU.map iU) ≫ qBar c
    have hD_geo : simplicialGeometricWeakEquivalences
        ((downwardClosureSub U).preimage (π' c)).ι :=
      simplicialGeometricWeakEquivalences_downwardClosurePreimage_of_kanComparison (π' c) U
        (hUcomp c)
    let pDU := preimageProj (π' c) (downwardClosureSub U)
    have hpDU : leftFibrations pDU :=
      leftFibrations.of_isPullback (isPullback_preimage_ι (π' c) (downwardClosureSub U)) (hπ'_left c)
    have hU_to_DU : simplicialGeometricWeakEquivalences
        (pullback.fst pDU (nerveSubposetToDownwardClosureSub U)) :=
      simplicialGeometricWeakEquivalences_of_pullback_cofinal pDU hpDU
        (isCofinal_nerveSubposetToDownwardClosureSub U)
    have hpbU : IsPullback
        (pullback.fst pDU (nerveSubposetToDownwardClosureSub U) ≫
          ((downwardClosureSub U).preimage (π' c)).ι)
        (pullback.snd pDU (nerveSubposetToDownwardClosureSub U))
        (π' c) iU := by
      have h := (IsPullback.of_hasPullback pDU (nerveSubposetToDownwardClosureSub U)).paste_horiz
        (isPullback_preimage_ι (π' c) (downwardClosureSub U))
      rwa [nerveSubposetToDownwardClosureSub_ι] at h
    have hU_to_A' : simplicialGeometricWeakEquivalences (pullback.fst (π' c) iU) := by
      have hfac : hpbU.isoPullback.hom ≫ pullback.fst (π' c) iU =
          pullback.fst pDU (nerveSubposetToDownwardClosureSub U) ≫
            ((downwardClosureSub U).preimage (π' c)).ι := hpbU.isoPullback_hom_fst
      rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso hpbU.isoPullback.hom,
        hfac]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ hU_to_DU hD_geo
    have hU_to_A_lift : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection (q c)) (liftU.map iU)) := by
      have h1 : simplicialGeometricWeakEquivalences (liftU.map (pullback.fst (π' c) iU)) :=
        (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2 hU_to_A'
      let e1 : liftU.obj (pullback (π' c) iU) ≅ pullback (liftU.map (π' c)) (liftU.map iU) :=
        PreservesPullback.iso liftU _ _
      let e2 : pullback (liftU.map (π' c)) (liftU.map iU) ≅
          pullback (pullback.snd pointedSpacesProjection (q c)) (liftU.map iU) :=
        pullbackIsoOfIso (shrinkLiftIso (E c)) (Iso.refl NU) (Iso.refl NA)
          (by rw [Iso.refl_hom, Category.comp_id, hπ'_lift c])
          (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
      have hcomm : (e1 ≪≫ e2).hom ≫
            pullback.fst (pullback.snd pointedSpacesProjection (q c)) (liftU.map iU) =
          liftU.map (pullback.fst (π' c) iU) ≫ (shrinkLiftIso (E c)).hom := by
        dsimp only [e1, e2]
        rw [Iso.trans_hom, Category.assoc, pullbackIsoOfIso_hom_fst,
          PreservesPullback.iso_hom_fst_assoc]
      rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (e1 ≪≫ e2).hom, hcomm]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ h1
        (simplicialGeometricWeakEquivalences.of_isIso _)
    have hBaseA : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection (qBar c))
          (simplicialRightConeDiagram.app NA)) :=
      (isColimitDiagram_iff_geometric_pointedBaseInclusion (qBar c)).1
        (hqBar_all (printedYonedaEvaluationVertex c))
    let pbBar := pullback.snd pointedSpacesProjection (qBar c)
    have hpbBar_left : leftFibrations pbBar :=
      leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
    have hPtU : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection qBarU)
          (simplicialRightConePoint.app NU)) :=
      simplicialGeometricWeakEquivalences_of_pullback_cofinal
        (pullback.snd pointedSpacesProjection qBarU)
        (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection)
        (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint NU))
    have hPtA : simplicialGeometricWeakEquivalences
        (pullback.fst pbBar (simplicialRightConePoint.app NA)) :=
      simplicialGeometricWeakEquivalences_of_pullback_cofinal pbBar hpbBar_left
        (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint NA))
    let coneMap := simplicialRightConeFunctor.map (liftU.map iU)
    have hConeMap_geo : simplicialGeometricWeakEquivalences (pullback.fst pbBar coneMap) := by
      let eBarU : pullback pbBar coneMap ≅ pullback pointedSpacesProjection qBarU :=
        pullbackLeftPullbackSndIso pointedSpacesProjection (qBar c) coneMap
      have hsq : simplicialRightConePoint.app NU ≫ coneMap =
          simplicialRightConePoint.app NA :=
        (simplicialRightConePoint.naturality (liftU.map iU)).symm.trans (Category.id_comp _)
      let pbPt : IsPullback
          (pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConePoint.app NU) ≫
            pullback.fst pbBar coneMap)
          (pullback.snd (pullback.snd pbBar coneMap) (simplicialRightConePoint.app NU))
          pbBar (simplicialRightConePoint.app NA) := by
        have h := (IsPullback.of_hasPullback (pullback.snd pbBar coneMap)
            (simplicialRightConePoint.app NU)).paste_horiz
          (IsPullback.of_hasPullback pbBar coneMap)
        rwa [hsq] at h
      have hPtU' : simplicialGeometricWeakEquivalences
          (pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConePoint.app NU)) := by
        let ePt : pullback (pullback.snd pbBar coneMap) (simplicialRightConePoint.app NU) ≅
            pullback (pullback.snd pointedSpacesProjection qBarU)
              (simplicialRightConePoint.app NU) :=
          pullbackIsoOfIso eBarU (Iso.refl _) (Iso.refl _)
            (by rw [Iso.refl_hom, Category.comp_id]; exact (pullbackLeftPullbackSndIso_hom_snd ..).symm)
            (by simp)
        have hc : ePt.hom ≫
              pullback.fst (pullback.snd pointedSpacesProjection qBarU)
                (simplicialRightConePoint.app NU) =
            pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConePoint.app NU) ≫
              eBarU.hom :=
          pullbackIsoOfIso_hom_fst ..
        rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eBarU.hom, ← hc]
        exact simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso _) hPtU
      let : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
        rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
        infer_instance
      have hcomp : simplicialGeometricWeakEquivalences
          (pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConePoint.app NU) ≫
            pullback.fst pbBar coneMap) := by
        rw [← pbPt.isoPullback_hom_fst]
        exact simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso _) hPtA
      exact (simplicialGeometricWeakEquivalences.precomp_iff _ _ hPtU').1 hcomp
    have hdiag : simplicialRightConeDiagram.app NU ≫ coneMap =
        liftU.map iU ≫ simplicialRightConeDiagram.app NA :=
      (simplicialRightConeDiagram.naturality (liftU.map iU)).symm
    let eBarU : pullback pbBar coneMap ≅ pullback pointedSpacesProjection qBarU :=
      pullbackLeftPullbackSndIso pointedSpacesProjection (qBar c) coneMap
    let eBaseA : pullback pbBar (simplicialRightConeDiagram.app NA) ≅ E c :=
      pullbackLeftPullbackSndIso pointedSpacesProjection (qBar c) (simplicialRightConeDiagram.app NA)
    let pbLeft : IsPullback
        (pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU) ≫
          pullback.fst pbBar coneMap)
        (pullback.snd (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU))
        pbBar (liftU.map iU ≫ simplicialRightConeDiagram.app NA) := by
      have h := (IsPullback.of_hasPullback (pullback.snd pbBar coneMap)
          (simplicialRightConeDiagram.app NU)).paste_horiz
        (IsPullback.of_hasPullback pbBar coneMap)
      rwa [hdiag] at h
    let pbRight : IsPullback
        (pullback.fst (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU) ≫
          pullback.fst pbBar (simplicialRightConeDiagram.app NA))
        (pullback.snd (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU))
        pbBar (liftU.map iU ≫ simplicialRightConeDiagram.app NA) :=
      (IsPullback.of_hasPullback (pullback.snd pbBar (simplicialRightConeDiagram.app NA))
          (liftU.map iU)).paste_horiz
        (IsPullback.of_hasPullback pbBar (simplicialRightConeDiagram.app NA))
    let eLR : pullback (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU) ≅
        pullback (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU) :=
      pbLeft.isoPullback ≪≫ pbRight.isoPullback.symm
    have hLR : eLR.hom ≫
          pullback.fst (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU) ≫
            pullback.fst pbBar (simplicialRightConeDiagram.app NA) =
        pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU) ≫
          pullback.fst pbBar coneMap := by
      dsimp only [eLR]
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      have hr : pbRight.isoPullback.inv ≫
          (pullback.fst (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU) ≫
            pullback.fst pbBar (simplicialRightConeDiagram.app NA)) =
          pullback.fst pbBar (liftU.map iU ≫ simplicialRightConeDiagram.app NA) := by
        rw [Iso.inv_comp_eq]
        exact pbRight.isoPullback_hom_fst.symm
      rw [hr, pbLeft.isoPullback_hom_fst]
    have hRight1 : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU)) := by
      let e1 : pullback (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU) ≅
          pullback (pullback.snd pointedSpacesProjection (q c)) (liftU.map iU) :=
        pullbackIsoOfIso eBaseA (Iso.refl _) (Iso.refl _)
          (by rw [Iso.refl_hom, Category.comp_id]; exact (pullbackLeftPullbackSndIso_hom_snd ..).symm)
          (by simp)
      have hc : e1.hom ≫ pullback.fst (pullback.snd pointedSpacesProjection (q c)) (liftU.map iU) =
          pullback.fst (pullback.snd pbBar (simplicialRightConeDiagram.app NA)) (liftU.map iU) ≫
            eBaseA.hom :=
        pullbackIsoOfIso_hom_fst ..
      rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ eBaseA.hom, ← hc]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _) hU_to_A_lift
    let : simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    have hLeftComp : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU) ≫
          pullback.fst pbBar coneMap) := by
      rw [← hLR]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hRight1 hBaseA)
    have hBaseU' : simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU)) :=
      (simplicialGeometricWeakEquivalences.postcomp_iff _ _ hConeMap_geo).1 hLeftComp
    let eBaseU : pullback (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU) ≅
        pullback (pullback.snd pointedSpacesProjection qBarU)
          (simplicialRightConeDiagram.app NU) :=
      pullbackIsoOfIso eBarU (Iso.refl _) (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id]; exact (pullbackLeftPullbackSndIso_hom_snd ..).symm)
        (by simp)
    have hfinal : eBaseU.hom ≫
          pullback.fst (pullback.snd pointedSpacesProjection qBarU)
            (simplicialRightConeDiagram.app NU) =
        pullback.fst (pullback.snd pbBar coneMap) (simplicialRightConeDiagram.app NU) ≫
          eBarU.hom :=
      pullbackIsoOfIso_hom_fst ..
    change simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection qBarU)
        (simplicialRightConeDiagram.app NU))
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso eBaseU.hom, hfinal]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ hBaseU'
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact (isColimitDiagram_functorSimplicialSet_iff cU
    (fun s ↦ ⟨cU ≫ evalAtVertex s spaces.{u}, (Category.assoc _ _ _).symm, hpointwise s⟩)).2
    hpointwise

/-- **HTT Lemma 5.4.3.3** (for `K : SSet.{u}`): Let `κ < τ` be uncountable regular
cardinals, `C` a `τ`-small quasicategory whose morphism spaces are essentially
`κ`-small, `p : K ⟶ C` a diagram indexed by a `τ`-filtered quasicategory `K`, and
`pBar : (ulift K)▷ ⟶ P(C)` a colimit diagram extending `j ∘ p`. Then there exist
a `τ`-small simplicial set `K'` and a map `i : K' ⟶ K` such that the restricted
cone `(ulift i)▷ ≫ pBar` is a colimit diagram. -/
theorem exists_smallColimitSubdiagram_of_filteredYoneda
    {C K : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)))
    (hK : IsKappaFiltered K τ)
    (p : K ⟶ C)
    (pBar : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ printedPresheaves C)
    (hp : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫ pBar =
      (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding C)
    (hpColim : IsColimitDiagram pBar) :
    ∃ (K' : SSet.{u}) (i : K' ⟶ K), IsKappaSmall K' τ ∧
      IsColimitDiagram (simplicialRightConeFunctor.map
        ((SSet.uliftFunctor.{u + 1, u}).map i) ≫ pBar) := by
  obtain ⟨A, instA, jA, hA_ub, hA_cof⟩ := exists_cofinal_filteredPoset hK
  let : IsCardinalFiltered A τ := isCardinalFiltered_of_upperBounds_local (fun f hf ↦ by
    obtain ⟨b, hb⟩ := hA_ub (Set.range f)
      (hf.of_surjective (fun x ↦ ⟨f x, x, rfl⟩) (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩))
    exact ⟨b, fun x ↦ hb (f x) ⟨x, rfl⟩⟩)
  have hA_colim : IsColimitDiagram
      (simplicialRightConeFunctor.map (liftU.map jA) ≫ pBar) :=
    (isColimitDiagram_restrict_iff ((isCofinal_cofinalLift_iff.{u, u + 1} jA).2 hA_cof) pBar).1
      hpColim
  have hA_base : simplicialRightConeDiagram.app (liftU.obj (nerve A)) ≫
      (simplicialRightConeFunctor.map (liftU.map jA) ≫ pBar) =
      liftU.map (jA ≫ p) ≫ printedYonedaEmbedding C := by
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, hp, liftU.map_comp, Category.assoc]
  obtain ⟨U, hUsize, hUfilt, hUcolim⟩ :=
    exists_smallFilteredSubposet_colimit_of_filteredYoneda hκ hκτ hC hMap (jA ≫ p)
      (simplicialRightConeFunctor.map (liftU.map jA) ≫ pBar) hA_base hA_colim
  refine ⟨nerve U, nerveMap (setInclusionFunctor U) ≫ jA,
    isKappaSmall_nerve_of_hasCardinalLT (hκ.trans hκτ) hUsize, ?_⟩
  have hcomp : simplicialRightConeFunctor.map
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap (setInclusionFunctor U) ≫ jA)) ≫ pBar =
      simplicialRightConeFunctor.map (liftU.map (nerveMap (setInclusionFunctor U))) ≫
        (simplicialRightConeFunctor.map (liftU.map jA) ≫ pBar) := by
    rw [Functor.map_comp, simplicialRightConeFunctor.map_comp, Category.assoc]
  exact congrArg (fun c : simplicialRightCone (liftU.obj (nerve U)) ⟶ printedPresheaves C ↦
    IsColimitDiagram c) hcomp.symm ▸ hUcolim

/-- `IsKappaSmall` is preserved by `SSet.uliftFunctor`. -/
private theorem isKappaSmall_ulift {X : SSet.{u}} {τ : Cardinal.{v}} (hX : IsKappaSmall X τ) :
    IsKappaSmall (liftU.obj X) τ := by
  have he : (liftU.obj X).N ≃ X.N :=
    { toFun := fun s ↦ SSet.N.mk s.simplex.down (by
        intro hdeg
        exact s.nonDegenerate (by
          rcases hdeg with ⟨m, α, hα, y, hy⟩
          exact ⟨m, α, hα, ULift.up y, congrArg ULift.up hy⟩))
      invFun := fun s ↦ SSet.N.mk (ULift.up s.simplex) (by
        intro hdeg
        exact s.nonDegenerate (by
          rcases hdeg with ⟨m, α, hα, y, hy⟩
          exact ⟨m, α, hα, y.down, congrArg ULift.down hy⟩))
      left_inv := fun s ↦ by
        obtain ⟨n, x, rfl⟩ := s.mk_surjective; rfl
      right_inv := fun s ↦ by
        obtain ⟨n, x, rfl⟩ := s.mk_surjective; rfl }
  exact hX.of_injective he he.injective

/-- `IsKappaFiltered` is preserved and reflected by `SSet.uliftFunctor`. -/
private theorem isKappaFiltered_ulift_iff_local (X : SSet.{u}) (τ : Cardinal.{v}) :
    IsKappaFiltered (liftU.obj X) τ ↔ IsKappaFiltered X τ := by
  rw [isKappaFiltered_iff_shared, isKappaFiltered_iff_shared]
  exact LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff X τ

/-- **HTT Lemma 5.4.3.3** (degreewise `u`-small `K : SSet.{u + 1}` version, matching
`printedYonedaDensityIndex` and `indObjects`): there exist a `τ`-small simplicial set
`K' : SSet.{u + 1}` and a map `i : K' ⟶ K` such that `i▷ ≫ pBar` is a colimit diagram. -/
theorem exists_smallColimitSubdiagram_of_filteredYoneda_small
    {C : SSet.{u}} [C.Quasicategory] {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)))
    (hK : IsKappaFiltered K τ)
    (p : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (pBar : simplicialRightCone K ⟶ printedPresheaves C)
    (hp : simplicialRightConeDiagram.app K ≫ pBar = p ≫ printedYonedaEmbedding C)
    (hpColim : IsColimitDiagram pBar) :
    ∃ (K' : SSet.{u + 1}) (i : K' ⟶ K), IsKappaSmall K' τ ∧
      IsColimitDiagram (simplicialRightConeFunctor.map i ≫ pBar) := by
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : liftU.obj K₀ ≅ K := shrinkLiftIso K
  have hK₀ : IsKappaFiltered K₀ τ := by
    have hlift : IsKappaFiltered (liftU.obj K₀) τ :=
      (isKappaFiltered_iff_of_iso eK τ).2 hK
    exact (isKappaFiltered_ulift_iff_local K₀ τ).1 hlift
  let p₀ : K₀ ⟶ C := FunctorToTypes.shrinkMap.{u} p ≫ (uliftShrinkIso C).hom
  have hp₀ : liftU.map p₀ = eK.hom ≫ p := by
    rw [liftU.map_comp, liftU_uliftShrinkIso_hom]
    exact shrinkLiftIso_naturality p
  let pBar₀ : simplicialRightCone (liftU.obj K₀) ⟶ printedPresheaves C :=
    simplicialRightConeFunctor.map eK.hom ≫ pBar
  have hp₀_base : simplicialRightConeDiagram.app (liftU.obj K₀) ≫ pBar₀ =
      liftU.map p₀ ≫ printedYonedaEmbedding C := by
    dsimp only [pBar₀]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, hp, ← Category.assoc, hp₀]
  have hp₀_colim : IsColimitDiagram pBar₀ :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) pBar).1 hpColim
  obtain ⟨K', i', hK'small, hcolim⟩ :=
    exists_smallColimitSubdiagram_of_filteredYoneda hκ hκτ hC hMap hK₀ p₀ pBar₀ hp₀_base hp₀_colim
  refine ⟨liftU.obj K', liftU.map i' ≫ eK.hom, isKappaSmall_ulift hK'small, ?_⟩
  have hcomp : simplicialRightConeFunctor.map (liftU.map i' ≫ eK.hom) ≫ pBar =
      simplicialRightConeFunctor.map (liftU.map i') ≫ pBar₀ := by
    rw [simplicialRightConeFunctor.map_comp, Category.assoc]
  exact congrArg (fun c : simplicialRightCone (liftU.obj K') ⟶ printedPresheaves C ↦
    IsColimitDiagram c) hcomp.symm ▸ hcolim

end Lemma5433

/-! ## Section 6: HTT Proposition 5.4.3.4 -/

section Proposition5434

/-- Given a map `iBar : K'▷ ⟶ K` extending `i : K' ⟶ K` and a cone `pBar : K▷ ⟶ D`,
the joined map `K' ⋆ Δ¹ ⟶ D` exhibits a morphism in `D_{q/}` from the cone `iBar ≫ p`
to the restricted cone `i▷ ≫ pBar`. -/
private def coneExtensionToUndercategoryEdge {K' K D : SSet.{u}}
    {i : K' ⟶ K} (iBar : simplicialRightCone K' ⟶ K)
    (hiBar : simplicialRightConeDiagram.app K' ≫ iBar = i)
    (pBar : simplicialRightCone K ⟶ D) :
    (simplicialUndercategory (simplicialRightConeDiagram.app K' ≫
        (simplicialRightConeFunctor.map i ≫ pBar))) _⦋1⦌ := by
  let q := simplicialRightConeDiagram.app K' ≫ (simplicialRightConeFunctor.map i ≫ pBar)
  let σ : simplicialJoin K' (Δ[1] : SSet.{u}) ⟶ D :=
    simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
      (simplicialJoinAssociator K' (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
        simplicialRightConeFunctor.map iBar ≫ pBar
  have hσ : simplicialJoinInl K' (Δ[1] : SSet.{u}) ≫ σ = q := by
    dsimp only [σ, q]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : simplicialJoinInl K' (Δ[1] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) =
        simplicialJoinInl K' (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
      rw [simplicialJoinInl_naturality, Category.id_comp]
    rw [h1]
    have h2 : simplicialJoinInl K' (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
        (simplicialJoinAssociator K' (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv =
        simplicialJoinInl K' (Δ[0] : SSet.{u}) ≫
          simplicialJoinInl (simplicialJoin K' (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) := by
      apply (Iso.comp_inv_eq (simplicialJoinAssociator K' (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}))).2
      have hnat := simplicialJoinInl_naturality (𝟙 K') (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
      rw [Category.id_comp] at hnat
      have hassoc := simplicialJoinInl_comp_associator K' (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})
      exact hnat.symm.trans ((congrArg (simplicialJoinInl K' (Δ[0] : SSet.{u}) ≫ ·) hassoc.symm).trans
        (Category.assoc _ _ _).symm)
    calc
      simplicialJoinInl K' (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
          ((simplicialJoinAssociator K' (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
            simplicialRightConeFunctor.map iBar ≫ pBar)
        = (simplicialJoinInl K' (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
            (simplicialJoinAssociator K' (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv) ≫
            (simplicialRightConeFunctor.map iBar ≫ pBar) :=
          (Category.assoc _ _ _).symm
      _ = simplicialRightConeDiagram.app K' ≫
            ((simplicialRightConeDiagram.app (simplicialRightCone K') ≫
              simplicialRightConeFunctor.map iBar) ≫ pBar) := by
          rw [h2]
          exact (Category.assoc _ _ _).trans
            (congrArg (simplicialRightConeDiagram.app K' ≫ ·) (Category.assoc _ _ _).symm)
      _ = simplicialRightConeDiagram.app K' ≫ (simplicialRightConeFunctor.map i ≫ pBar) := by
          have hnat_i : i ≫ simplicialRightConeDiagram.app K =
              simplicialRightConeDiagram.app K' ≫ simplicialRightConeFunctor.map i :=
            simplicialRightConeDiagram.naturality i
          rw [← simplicialRightConeDiagram.naturality iBar, Functor.id_map,
            ← Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app K') iBar,
            hiBar, hnat_i]
          exact Category.assoc _ _ _
  exact SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv q Δ[1]).symm ⟨σ, hσ⟩)

/-- **HTT Proposition 5.4.3.4** (degreewise `u`-small `K : SSet.{u + 1}` version):
For uncountable regular cardinals `κ < τ`, a `τ`-small quasicategory `C` with
essentially `κ`-small morphism spaces, and a `τ`-filtered colimit cone `pBar`
extending `p ≫ printedYonedaEmbedding C`, the cone vertex arises as a
homotopy-category retract of `printedYonedaVertex c` for some vertex `c` of `C`. -/
theorem exists_retract_printedYoneda_of_filteredColimit_small
    {C : SSet.{u}} [C.Quasicategory] {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)))
    (hK : IsKappaFiltered K τ)
    (p : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (pBar : simplicialRightCone K ⟶ printedPresheaves C)
    (hp : simplicialRightConeDiagram.app K ≫ pBar = p ≫ printedYonedaEmbedding C)
    (hpColim : IsColimitDiagram pBar) :
    ∃ c : C _⦋0⦌, Nonempty (Retract
      (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ pBar)))
      (HomotopyCategory.mk (printedYonedaVertex c))) := by
  obtain ⟨K', i, hK'small, hColim'⟩ :=
    exists_smallColimitSubdiagram_of_filteredYoneda_small hκ hκτ hC hMap hK p pBar hp hpColim
  obtain ⟨iBar, hiBar⟩ := hK.2.2 hK'small i
  let pBar' := simplicialRightConeFunctor.map i ≫ pBar
  let q := simplicialRightConeDiagram.app K' ≫ pBar'
  let U := simplicialUndercategory q
  let : U.Quasicategory := quasicategory_simplicialUndercategory q
  let xTil : U _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv q).symm ⟨pBar', rfl⟩
  have hxInit : SimplicialMap.IsHInitial xTil :=
    (isColimitDiagram_iff_isHInitial pBar').1 hColim'
  obtain ⟨hInit⟩ := hxInit.isInitial_homotopyCategory
  let e : U _⦋1⦌ := coneExtensionToUndercategoryEdge iBar hiBar pBar
  let cTil : U _⦋0⦌ := U.map (SimplexCategory.δ (1 : Fin 2)).op e
  have hsymm_face (k : Fin 2) :
      stdSimplex.δ k ≫ SSet.yonedaEquiv.symm e =
        SSet.yonedaEquiv.symm (U.map (SimplexCategory.δ k).op e) := by
    ext m α
    change U.map ((SimplexCategory.δ k).op ≫ α.down.op) e =
      U.map α.down.op (U.map (SimplexCategory.δ k).op e)
    rw [Functor.map_comp]
    rfl
  have hx_cone : (simplicialUndercategoryHomEquiv q Δ[0] (SSet.yonedaEquiv.symm xTil)).val =
      pBar' := by
    have hv := congrArg Subtype.val
      (Equiv.apply_symm_apply (simplicialUndercategoryVertexEquiv q) ⟨pBar', rfl⟩)
    rw [simplicialUndercategoryVertexEquiv_apply_val] at hv
    exact hv
  let rU : HomotopyCategory.mk cTil ⟶ HomotopyCategory.mk xTil := by
    have htarget : U.map (SimplexCategory.δ (0 : Fin 2)).op e = xTil := by
      apply SSet.yonedaEquiv.symm.injective
      apply (simplicialUndercategoryHomEquiv q Δ[0]).injective
      apply Subtype.ext
      have hnat := simplicialUndercategoryHomEquiv_naturality q (stdSimplex.δ (0 : Fin 2))
        (SSet.yonedaEquiv.symm e)
      rw [← hsymm_face 0, hnat, hx_cone]
      have he_val : (simplicialUndercategoryHomEquiv q Δ[1] (SSet.yonedaEquiv.symm e)).val =
          simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
            (simplicialJoinAssociator K' (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv ≫
              simplicialRightConeFunctor.map iBar ≫ pBar := by
        dsimp only [e, coneExtensionToUndercategoryEdge]
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      rw [he_val]
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
      have hpair : simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) =
          simplicialJoinBifunctor.map (𝟙 K' ×ₘ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]) := by
        rw [← Functor.map_comp, prod_comp, Category.id_comp, hδ0]
      have hassoc : simplicialJoinBifunctor.map
            (𝟙 K' ×ₘ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]) ≫
          (simplicialJoinAssociator K' (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv =
          simplicialJoinBifunctor.map (simplicialJoinInl K' Δ[0] ×ₘ 𝟙 Δ[0]) :=
        (Iso.comp_inv_eq (simplicialJoinAssociator K' Δ[0] Δ[0])).2
          (simplicialJoinMapInl_comp_associator K' Δ[0] Δ[0]).symm
      have hrew : simplicialJoinBifunctor.map (𝟙 ((𝟭 SSet).obj K') ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
              (simplicialJoinAssociator K' (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv ≫
                simplicialRightConeFunctor.map iBar ≫ pBar =
          ((simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
              simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv)) ≫
            (simplicialJoinAssociator K' (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv) ≫
              (simplicialRightConeFunctor.map iBar ≫ pBar) :=
        ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
      rw [hrew, hpair, hassoc]
      change simplicialRightConeFunctor.map (simplicialRightConeDiagram.app K') ≫
          simplicialRightConeFunctor.map iBar ≫ pBar = pBar'
      rw [← Category.assoc, ← simplicialRightConeFunctor.map_comp, hiBar]
    exact HomotopyCategory.homMk ⟨e, rfl, htarget⟩
  let sU : HomotopyCategory.mk xTil ⟶ HomotopyCategory.mk cTil := hInit.to _
  have hretU : Retract (HomotopyCategory.mk xTil) (HomotopyCategory.mk cTil) :=
    ⟨sU, rU, hInit.hom_ext _ _⟩
  let F := mapHomotopyCategory (simplicialUndercategoryProjection q)
  let hretP := hretU.map F
  let c : C _⦋0⦌ := (SSet.yonedaEquiv (simplicialRightConePoint.app K' ≫ iBar ≫ p)).down
  have hx_proj : (simplicialUndercategoryProjection q).app (op ⦋0⦌) xTil =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ pBar) := by
    have h := simplicialUndercategoryProjection_homEquiv q (SSet.yonedaEquiv.symm xTil)
    have h' : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection q).app (op ⦋0⦌) xTil) =
        simplicialRightConePoint.app K' ≫ pBar' := by
      rw [← SSet.yonedaEquiv_symm_comp, h, hx_cone]
      rfl
    apply SSet.yonedaEquiv.symm.injective
    rw [h', Equiv.symm_apply_apply]
    dsimp only [pBar']
    rw [← Category.assoc]
    have hpt : simplicialRightConePoint.app K' ≫ simplicialRightConeFunctor.map i =
        simplicialRightConePoint.app K :=
      (simplicialRightConePoint.naturality i).symm.trans (Category.id_comp _)
    rw [hpt]
  have hc_proj : (simplicialUndercategoryProjection q).app (op ⦋0⦌) cTil =
      printedYonedaVertex c := by
    have h := simplicialUndercategoryProjection_homEquiv q (SSet.yonedaEquiv.symm cTil)
    have hnat := simplicialUndercategoryHomEquiv_naturality q (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm e)
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, h, ← hsymm_face 1, hnat]
    dsimp only [e, coneExtensionToUndercategoryEdge]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
    have hstep : simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫
          (simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            (simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
            (simplicialJoinAssociator K' Δ[0] Δ[0]).inv)) =
        simplicialRightConePoint.app K' ≫
          simplicialRightConeDiagram.app (simplicialRightCone K') := by
      have hpair : simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) =
          simplicialJoinBifunctor.map (𝟙 K' ×ₘ simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0]) := by
        rw [← Functor.map_comp, prod_comp, Category.id_comp, hδ1]
      have h1 : simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            (simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
            (simplicialJoinAssociator K' Δ[0] Δ[0]).inv) =
          simplicialJoinBifunctor.map (𝟙 K' ×ₘ simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0]) ≫
            (simplicialJoinAssociator K' Δ[0] Δ[0]).inv :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hpair)
      rw [h1]
      have h2 : (simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K' ×ₘ simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0])) ≫
            (simplicialJoinAssociator K' Δ[0] Δ[0]).inv =
          simplicialRightConePoint.app K' ≫
            simplicialRightConeDiagram.app (simplicialRightCone K') := by
        apply (Iso.comp_inv_eq (simplicialJoinAssociator K' Δ[0] Δ[0])).2
        have h3 := simplicialJoinInl_comp_associator K' (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
        exact (congrArg (simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫ ·) h3.symm).trans
          (Category.assoc _ _ _).symm
      exact (Category.assoc _ _ _).symm.trans h2
    have hcalc : simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
            simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
              (simplicialJoinAssociator K' Δ[0] Δ[0]).inv ≫
                simplicialRightConeFunctor.map iBar ≫ pBar =
        SSet.yonedaEquiv.symm (printedYonedaVertex c) := by
      have hassoc1 : simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
              simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
                (simplicialJoinAssociator K' Δ[0] Δ[0]).inv ≫
                  simplicialRightConeFunctor.map iBar ≫ pBar =
          (simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫
              (simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
                (simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
                  (simplicialJoinAssociator K' Δ[0] Δ[0]).inv))) ≫
              (simplicialRightConeFunctor.map iBar ≫ pBar) :=
        ((Category.assoc _ _ _).trans
          (congrArg (simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫ ·)
            ((Category.assoc _ _ _).trans
              (congrArg (simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ ·)
                (Category.assoc _ _ _))))).symm
      calc
        simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
              simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
                (simplicialJoinAssociator K' Δ[0] Δ[0]).inv ≫
                  simplicialRightConeFunctor.map iBar ≫ pBar
          = (simplicialJoinInr K' (Δ[0] : SSet.{u + 1}) ≫
              (simplicialJoinBifunctor.map (𝟙 K' ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
                (simplicialJoinBifunctor.map (𝟙 K' ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
                  (simplicialJoinAssociator K' Δ[0] Δ[0]).inv))) ≫
              (simplicialRightConeFunctor.map iBar ≫ pBar) := hassoc1
        _ = simplicialRightConePoint.app K' ≫
              ((simplicialRightConeDiagram.app (simplicialRightCone K') ≫
                simplicialRightConeFunctor.map iBar) ≫ pBar) := by
            rw [hstep]
            exact (Category.assoc _ _ _).trans
              (congrArg (simplicialRightConePoint.app K' ≫ ·) (Category.assoc _ _ _).symm)
        _ = (simplicialRightConePoint.app K' ≫ iBar ≫ p) ≫ printedYonedaEmbedding C := by
            rw [← simplicialRightConeDiagram.naturality iBar, Functor.id_map, Category.assoc, hp]
            simp only [Category.assoc]
        _ = SSet.yonedaEquiv.symm (printedYonedaVertex c) := by
            let c' : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ := ULift.up c
            have hpt : simplicialRightConePoint.app K' ≫ iBar ≫ p =
                SSet.yonedaEquiv.symm c' :=
              (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
            rw [hpt]
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hcalc
  refine ⟨c, ⟨?_⟩⟩
  have hxEq : F.obj (HomotopyCategory.mk xTil) =
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ pBar)) := by
    change HomotopyCategory.mk ((simplicialUndercategoryProjection q).app (op ⦋0⦌) xTil) = _
    rw [hx_proj]
  have hcEq : F.obj (HomotopyCategory.mk cTil) = HomotopyCategory.mk (printedYonedaVertex c) := by
    change HomotopyCategory.mk ((simplicialUndercategoryProjection q).app (op ⦋0⦌) cTil) = _
    rw [hc_proj]
  rw [← hxEq, ← hcEq]
  exact hretP

/-- **HTT Proposition 5.4.3.4** (for `K : SSet.{u}`): For uncountable regular cardinals
`κ < τ`, a `τ`-small quasicategory `C` with essentially `κ`-small morphism spaces,
and a `τ`-filtered colimit cone `pBar` extending `p ≫ printedYonedaEmbedding C`,
the cone vertex arises as a homotopy-category retract of `printedYonedaVertex c`
for some vertex `c` of `C`. -/
theorem exists_retract_printedYoneda_of_filteredColimit
    {C K : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)))
    (hK : IsKappaFiltered K τ)
    (p : K ⟶ C)
    (pBar : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ printedPresheaves C)
    (hp : simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫ pBar =
      (SSet.uliftFunctor.{u + 1, u}).map p ≫ printedYonedaEmbedding C)
    (hpColim : IsColimitDiagram pBar) :
    ∃ c : C _⦋0⦌, Nonempty (Retract
      (HomotopyCategory.mk (SSet.yonedaEquiv
        (simplicialRightConePoint.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫ pBar)))
      (HomotopyCategory.mk (printedYonedaVertex c))) :=
  exists_retract_printedYoneda_of_filteredColimit_small hκ hκτ hC hMap
    ((isKappaFiltered_ulift_iff_local K τ).2 hK) (liftU.map p) pBar hp hpColim

end Proposition5434

end

end HigherToposTheory
