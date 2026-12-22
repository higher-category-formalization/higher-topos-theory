module

public import HigherToposTheory.Chapter2.CovariantModelCategory
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
public import HigherToposTheory.Chapter4.RelativeNerveComparison
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import HigherToposTheory.Chapter2.SimplicialFactorizations
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjoint
import all HigherToposTheory.Chapter3.RelativeNerveQuillen
import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import HigherToposTheory.Chapter2.CovariantModelStructure
import HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter2.CovariantPerfectness
import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointIdentity
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter1.GeometricKanLifting

/-!
# The relative nerve of a diagram over a base

For a diagram `Φ : D ⥤ Over C` of simplicial sets over `C`, the relative nerve of the underlying
diagram maps to `C × N(D)`, with fiber `Φ d` over `C × {d}`. This file studies the right Kan
extension `Φ` of an injectively fibrant diagram `F : J ⥤ Over C` along `ι : J ⥤ D`, for the
covariant model structure over `C`.

* `leftFibrations_relativeNerveOverProjection`: the projection to `C × N(D)` is a left fibration.
* `isPullback_relativeNerveOverProjection`: its fiber over `C × {d}` is `Φ d`.
* `trivialKanFibrations_sectionSpaceRestriction_relativeNerveOver`: for `ι` fully faithful with
  injective nerve and a vertex `x` of `C`, sections over `{x} × N(D)` restrict to sections over
  `{x} × N(J)` by a trivial Kan fibration.

The proofs transpose lifting problems to diagrams, where the injective extension property applies.
The construction gives strict models of limit cones of space-valued functors on `C`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.RelativeNerve LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} {J D : Type u} [SmallCategory J] [SmallCategory D]

/-- The structure maps of a diagram over `C`, as one natural transformation. -/
@[expose] def overStructureMap (Φ : D ⥤ Over C) :
    Φ ⋙ Over.forget C ⟶ (Functor.const D).obj C where
  app d := (Φ.obj d).hom
  naturality _ _ f := (Over.w (Φ.map f)).trans (Category.comp_id _).symm

/-- The map from the relative nerve of a diagram over `C` to `C`. -/
@[expose] def relativeNerveBaseMap (Φ : D ⥤ Over C) :
    relativeNerve (Φ ⋙ Over.forget C) ⟶ C :=
  relativeNerveCoconeMap (overStructureMap Φ)

/-- The projection of the relative nerve of a diagram over `C` to `C × N(D)`. -/
@[expose] def relativeNerveOverProjection (Φ : D ⥤ Over C) :
    relativeNerve (Φ ⋙ Over.forget C) ⟶ C ⊗ nerve D :=
  lift (relativeNerveBaseMap Φ) (relativeNerveProjection _)

/-- The extension property of a diagram over `C` for pointwise covariant acyclic cofibrations.
It holds for the fibrant objects of the injective model structure on diagrams in the covariant
model category over `C`. -/
@[expose] def IsCovariantInjectivelyFibrant (F : J ⥤ Over C) : Prop :=
  ∀ ⦃X Y : J ⥤ Over C⦄ (i : X ⟶ Y), (∀ j, Mono (i.app j).left) →
    (∀ j, covariantHEquivalences C (i.app j)) → ∀ a : X ⟶ F, ∃ b : Y ⟶ F, i ≫ b = a

/-! ### Transposition over the base -/

/-- The value at `d` of the left adjoint, over `C`. -/
private def overValues (X : Over (nerve D)) (φ : X.left ⟶ C) : D ⥤ Over C where
  obj d := Over.mk (leftAdjointValueToInput X d ≫ φ)
  map f := Over.homMk ((leftAdjointFunctor.obj X).map f) rfl
  map_id d := Over.OverMorphism.ext ((leftAdjointFunctor.obj X).map_id d)
  map_comp f g := Over.OverMorphism.ext ((leftAdjointFunctor.obj X).map_comp f g)

private def overValuesMap {X Y : Over (nerve D)} (f : X ⟶ Y) (φ : Y.left ⟶ C) :
    overValues X (f.left ≫ φ) ⟶ overValues Y φ where
  app d := Over.homMk ((leftAdjointFunctor.map f).app d) rfl
  naturality _ _ g := Over.OverMorphism.ext ((leftAdjointFunctor.map f).naturality g)

private theorem hom_ext_leftAdjointValueToInput {X : Over (nerve D)} {f g : X.left ⟶ C}
    (h : ∀ d, leftAdjointValueToInput X d ≫ f = leftAdjointValueToInput X d ≫ g) : f = g := by
  ext n x
  let s : LeftAdjointSimplex X ((X.hom.app n x).obj (Fin.last _)) n := ⟨x, _, rfl, 𝟙 _⟩
  exact ConcreteCategory.congr_hom (congr_app (h _) n) s

/-- The transpose of a map to the relative nerve is compatible with the maps to `C`. -/
private theorem transpose_app_hom {Φ : D ⥤ Over C} {X : Over (nerve D)}
    (a : X ⟶ relativeNerveFunctor.obj (Φ ⋙ Over.forget C)) (d : D) :
    ((adjunction.homEquiv _ _).symm a).app d ≫ (Φ.obj d).hom =
      leftAdjointValueToInput X d ≫ a.left ≫ relativeNerveBaseMap Φ := by
  rw [Adjunction.homEquiv_counit]
  ext ⟨⟨n⟩⟩ s
  let t := LeftAdjointSimplex.map a s
  change (Φ.obj d).hom.app (op ⦋n⦌) (counitValue t) =
    (relativeNerveBaseMap Φ).app (op ⦋n⦌) (a.left.app (op ⦋n⦌) s.simplex)
  have h := Over.w (Φ.map (eqToHom (congrArg (fun σ : ComposableArrows D n ↦
    σ.obj (Fin.last _)) t.over) ≫ t.hom))
  exact (ConcreteCategory.congr_hom (congr_app h (op ⦋n⦌)) _).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (relativeNerveCoconeMap_app (overStructureMap Φ) t.simplex).symm)

/-- **Lifting into the relative nerve over `C × N(D)`.** Let `Φ` be the right Kan extension of
`F : J ⥤ Over C` along `ι : J ⥤ D`, where `F` has the extension property for pointwise acyclic
cofibrations. Then the projection has the right lifting property for each monomorphism `i` over
`C × N(D)` whose values under the left adjoint of the relative nerve are covariant
equivalences at the objects `ι j`. -/
private theorem exists_lift_relativeNerveOverProjection {Φ : D ⥤ Over C} {ι : J ⥤ D}
    {F : J ⥤ Over C} (α : ι ⋙ Φ ⟶ F) [Φ.IsRightKanExtension α]
    (hF : IsCovariantInjectivelyFibrant F)
    {X Y : Over (nerve D)} (i : X ⟶ Y) (φ : Y.left ⟶ C)
    (hi : ∀ j, Mono ((leftAdjointFunctor.map i).app (ι.obj j)))
    (hcov : ∀ j, covariantHEquivalences C ((overValuesMap i φ).app (ι.obj j)))
    (a : X ⟶ relativeNerveFunctor.obj (Φ ⋙ Over.forget C))
    (ha : a.left ≫ relativeNerveBaseMap Φ = i.left ≫ φ) :
    ∃ l : Y ⟶ relativeNerveFunctor.obj (Φ ⋙ Over.forget C),
      i ≫ l = a ∧ l.left ≫ relativeNerveBaseMap Φ = φ := by
  let e := fun X ↦ adjunction.homEquiv X (Φ ⋙ Over.forget C)
  let a' : overValues X (i.left ≫ φ) ⟶ Φ :=
    { app d := Over.homMk (((e X).symm a).app d) ((transpose_app_hom a d).trans
        (congrArg (leftAdjointValueToInput X d ≫ ·) ha))
      naturality _ _ f := Over.OverMorphism.ext (((e X).symm a).naturality f) }
  obtain ⟨b, hb⟩ := hF (Functor.whiskerLeft ι (overValuesMap i φ)) hi hcov
    (Functor.whiskerLeft ι a' ≫ α)
  let b' : overValues Y φ ⟶ Φ := Φ.liftOfIsRightKanExtension α _ b
  have hb' : overValuesMap i φ ≫ b' = a' := by
    apply Φ.hom_ext_of_isRightKanExtension α
    rw [Functor.whiskerLeft_comp, Category.assoc, Functor.liftOfIsRightKanExtension_fac, hb]
  let c : leftAdjointFunctor.obj Y ⟶ Φ ⋙ Over.forget C :=
    { app d := (b'.app d).left
      naturality _ _ f := congrArg CommaMorphism.left (b'.naturality f) }
  have hc : leftAdjointFunctor.map i ≫ c = (e X).symm a := by
    ext d : 2
    exact congrArg (fun t ↦ (t.app d).left) hb'
  refine ⟨e Y c, ?_, hom_ext_leftAdjointValueToInput fun d ↦ ?_⟩
  · rw [← Adjunction.homEquiv_naturality_left, hc, Equiv.apply_symm_apply]
  · rw [← transpose_app_hom, Equiv.symm_apply_apply]
    exact Over.w (b'.app d)

/-! ### The projection is a left fibration -/

private theorem isPullback_leftAdjointFunctor_map {X Y : Over (nerve D)} (i : X ⟶ Y) (d : D) :
    IsPullback (leftAdjointValueToInput X d) ((leftAdjointFunctor.map i).app d) i.left
      (leftAdjointValueToInput Y d) := by
  refine IsPullback.of_bot (v₂₁ := leftAdjointValueToOverNerve Y d) (v₂₂ := Y.hom)
    (h₃₁ := nerveMap (Over.forget d)) ?_ rfl (isPullback_leftAdjointValue Y d)
  have h := isPullback_leftAdjointValue X d
  rw [← Over.w i] at h
  exact h

variable {Φ : D ⥤ Over C} {ι : J ⥤ D} {F : J ⥤ Over C}

/-- The projection of the relative nerve to `C × N(D)` is a left fibration when the diagram is the
right Kan extension of an injectively fibrant one. -/
theorem leftFibrations_relativeNerveOverProjection (α : ι ⋙ Φ ⟶ F) [Φ.IsRightKanExtension α]
    (hF : IsCovariantInjectivelyFibrant F) :
    leftFibrations (relativeNerveOverProjection Φ) := by
  intro A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let X := Over.mk (i ≫ b ≫ snd _ _)
  let Y := Over.mk (b ≫ snd _ _)
  let f : X ⟶ Y := Over.homMk i rfl
  have hv (d : D) : leftAnodyneExtensions ((leftAdjointFunctor.map f).app d) := by
    have h := leftAnodyne_pullback_of_rightFibrations (rightFibrations_nerveMap_overForget d) f
      (fun _ _ _ hp ↦ hp i hi)
    let : leftAnodyneExtensions.{u}.RespectsIso := by
      unfold leftAnodyneExtensions
      infer_instance
    exact (leftAnodyneExtensions.arrow_mk_iso_iff (Arrow.isoMk (leftAdjointValueIso X d)
      (leftAdjointValueIso Y d) (leftAdjointValueIso_naturality f d).symm)).2 h
  have ha := sq.w =≫ snd _ _
  rw [relativeNerveOverProjection, Category.assoc, lift_snd, Category.assoc] at ha
  have ha' := sq.w =≫ fst _ _
  rw [relativeNerveOverProjection, Category.assoc, lift_fst, Category.assoc] at ha'
  obtain ⟨l, hl, hl'⟩ := exists_lift_relativeNerveOverProjection α hF f (b ≫ fst _ _)
    (fun j ↦ mono_of_isLeftAnodyne ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 (hv _)))
    (fun j ↦ covariantHEquivalences_of_isLeftAnodyne _
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 (hv _)))
    (Over.homMk a ha) ha'
  refine ⟨⟨l.left, congrArg CommaMorphism.left hl, ?_⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (l.left ≫ ·) (lift_fst _ _)).trans hl')
  · exact (Category.assoc _ _ _).trans ((congrArg (l.left ≫ ·) (lift_snd _ _)).trans (Over.w l))

/-- The fibre of the relative nerve over `C × {d}` is the value of the diagram at `d`. -/
theorem isPullback_relativeNerveOverProjection (Φ : D ⥤ Over C) (d : D) :
    IsPullback (relativeNerveFiberInclusion (Φ ⋙ Over.forget C) d) (Φ.obj d).hom
      (relativeNerveOverProjection Φ) (lift (𝟙 C) (SSet.const (nerveEquiv.symm d))) := by
  have hsq : IsPullback (lift (𝟙 C) (SSet.const (nerveEquiv.symm d)))
      (stdSimplex.isTerminalObj₀.{u}.from C) (snd C (nerve D))
      (SSet.const (nerveEquiv.symm d) : (Δ[0] : SSet.{u}) ⟶ nerve D) := by
    refine ⟨⟨by rw [lift_snd]; rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst _ _)
      (fun s ↦ ?_) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s m hm _ ↦ ?_)⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, s.condition]
        rfl
    · rw [← hm, Category.assoc, lift_fst, Category.comp_id]
  refine IsPullback.of_bot ?_ ?_ hsq
  · rw [relativeNerveOverProjection, lift_snd]
    convert isPullback_relativeNerveFiber (Φ ⋙ Over.forget C) d using 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply CartesianMonoidalCategory.hom_ext
    · rw [relativeNerveOverProjection, Category.assoc, lift_fst, Category.assoc, lift_fst,
        Category.comp_id]
      exact relativeNerveFiberInclusion_coconeMap (overStructureMap Φ) d
    · rw [relativeNerveOverProjection, Category.assoc, lift_snd, Category.assoc, lift_snd]
      exact (isPullback_relativeNerveFiber (Φ ⋙ Over.forget C) d).w

/-! ### Sections over the indexing category -/

/-- A geometric weak equivalence over a vertex of `C` is a covariant equivalence over `C`. -/
private theorem covariantHEquivalences_of_const {x : (Δ[0] : SSet.{u}) ⟶ C} {P Q : Over C}
    (f : P ⟶ Q) (y : Q.left ⟶ Δ[0]) (hQ : Q.hom = y ≫ x)
    (hf : simplicialGeometricWeakEquivalences f.left) : covariantHEquivalences C f := by
  let T := stdSimplex.isTerminalObj₀.{u}
  have hs (K : SSet.{u}) : IsIso (snd (Δ[0] : SSet.{u}) K) :=
    ⟨lift (T.from K) (𝟙 K), CartesianMonoidalCategory.hom_ext _ _ (T.hom_ext _ _)
      (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]), lift_snd _ _⟩
  let e (K : Over C) (y : K.left ⟶ Δ[0]) (h : K.hom = y ≫ x) :
      (sliceSimplicialTensor C K.left).obj (Over.mk x) ≅ K :=
    Over.isoMk (asIso (snd (Δ[0] : SSet.{u}) K.left)) (by
      rw [h, ← Category.assoc]
      change (snd _ _ ≫ y) ≫ x = fst _ _ ≫ x
      rw [T.hom_ext (snd _ _ ≫ y) (fst _ _)])
  have h := covariantHEquivalences_sliceSimplicialTensorParameter (Over.mk x) f.left hf
  let : (covariantHEquivalences C).RespectsIso :=
    let : (covariantHEquivalences C).HasTwoOutOfThreeProperty :=
      (isPerfectMorphismClass_covariantHEquivalences C).twoOutOfThree
    have hiso {P Q : Over C} (g : P ⟶ Q) [IsIso g] : covariantHEquivalences C g :=
      covariantHEquivalences_of_rlp_monomorphisms g (rlp_of_isIso _ _)
    MorphismProperty.RespectsIso.mk _ (fun g _ hg ↦ comp_mem _ _ _ (hiso g.hom) hg)
      (fun g _ hg ↦ comp_mem _ _ _ hg (hiso g.hom))
  refine ((covariantHEquivalences C).arrow_mk_iso_iff (Arrow.isoMk
    (e P (f.left ≫ y) (by rw [Category.assoc, ← hQ, Over.w])) (e Q y hQ) ?_)).1 h
  apply Over.OverMorphism.ext
  exact (whiskerLeft_snd _ _).symm

/-- For a fully faithful `ι`, the inclusion of `N(J)` in `N(D)` has weakly contractible values at
the objects of `J`. -/
private theorem isWeaklyContractible_leftAdjoint_nerveMap (ι : J ⥤ D) [ι.Full] [ι.Faithful]
    (j : J) : IsWeaklyContractible
      ((leftAdjointFunctor.obj (Over.mk (nerveMap ι) : Over (nerve D))).obj (ι.obj j)) := by
  let P := (leftAdjointFunctor.obj (Over.mk (𝟙 (nerve J)) : Over (nerve J))).obj j
  let Q := (leftAdjointFunctor.obj (Over.mk (nerveMap ι) : Over (nerve D))).obj (ι.obj j)
  let θ : P ⟶ Q :=
    { app n := ↾fun s ↦ ⟨s.simplex, (nerveMap ι).app n s.base,
        congrArg ((nerveMap ι).app n) s.over, ι.map s.hom⟩
      naturality n m a := by
        ext s
        refine LeftAdjointSimplex.ext_data rfl rfl (heq_of_eq ?_)
        change ι.map (LeftAdjointSimplex.lastMap a s.base ≫ s.hom) =
          LeftAdjointSimplex.lastMap a ((nerveMap ι).app n s.base) ≫ ι.map s.hom
        erw [LeftAdjointSimplex.lastMap_eq, LeftAdjointSimplex.lastMap_eq, ι.map_comp]
        rfl }
  have : IsIso θ := by
    have hn (n : SimplexCategoryᵒᵖ) : IsIso (θ.app n) := by
      rw [isIso_iff_bijective]
      refine ⟨fun s t h ↦ ?_, fun s ↦ ?_⟩
      · obtain ⟨x, σ, hσ, f⟩ := s
        obtain ⟨y, τ, hτ, g⟩ := t
        change x = σ at hσ
        change y = τ at hτ
        subst hσ hτ
        have hxy : x = y := congrArg LeftAdjointSimplex.simplex h
        subst hxy
        have hfg : ι.map f = ι.map g := by
          injection h with _ _ h
        rw [ι.map_injective hfg]
      · obtain ⟨x, σ, hσ, f⟩ := s
        subst hσ
        exact ⟨⟨x, x, rfl, ι.preimage f⟩, LeftAdjointSimplex.ext_data rfl rfl
          (heq_of_eq (ι.map_preimage f))⟩
    exact NatIso.isIso_of_isIso_app θ
  refine (isWeaklyContractible_iff_of_iso (asIso θ)).1 ?_
  refine (isWeaklyContractible_iff_of_iso
    (asIso (leftAdjointValueToOverNerve (Over.mk (𝟙 (nerve J))) j))).2 ?_
  exact isWeaklyContractible_nerve_of_isTerminal Over.mkIdTerminal

private theorem isPullback_preimage {X Y : SSet.{u}} (S : Y.Subcomplex) (q : X ⟶ Y) :
    IsPullback (S.fromPreimage q) (S.preimage q).ι S.ι q := by
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.snd ?_) (fun s ↦ ?_)
    (fun s ↦ Subcomplex.lift_ι _ _) fun s m _ hm ↦ ?_⟩⟩
  · rintro n _ ⟨x, rfl⟩
    have h := ConcreteCategory.congr_hom (congr_app s.condition n) x
    change (s.fst.app n x).val = q.app n (s.snd.app n x) at h
    change q.app n (s.snd.app n x) ∈ S.obj n
    exact h ▸ (s.fst.app n x).property
  · apply (cancel_mono S.ι).1
    exact s.condition.symm
  · apply (cancel_mono (S.preimage q).ι).1
    exact hm

/-- The restriction of the inclusion of `N(J)` in `N(D)` to the slice over an object of `J` is
anodyne. -/
private theorem anodyneExtensions_preimage_range (ι : J ⥤ D) [ι.Full] [ι.Faithful]
    [Mono (nerveMap ι)] (j : J) : anodyneExtensions
      ((Subcomplex.range (nerveMap ι)).preimage (nerveMap (Over.forget (ι.obj j)))).ι := by
  let d := ι.obj j
  let q := nerveMap (Over.forget d)
  let S := Subcomplex.range (nerveMap ι)
  let e : (Over.mk (nerveMap ι) : Over (nerve D)) ≅ Over.mk S.ι :=
    Over.isoMk (asIso (Subcomplex.toRange (nerveMap ι))) (Subcomplex.toRange_ι _)
  have hc : IsWeaklyContractible ((leftAdjointFunctor.obj (Over.mk S.ι : Over (nerve D))).obj d) :=
    (isWeaklyContractible_iff_of_iso ((leftAdjointFunctor.mapIso e).app d)).1
      (isWeaklyContractible_leftAdjoint_nerveMap ι j)
  have h₁ := isPullback_leftAdjointValue (Over.mk S.ι : Over (nerve D)) d
  have h₂ := isPullback_preimage S q
  apply (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).2
  refine ⟨inferInstance, simplicialGeometricWeakEquivalences_of_isWeaklyContractible _ ?_
    (isWeaklyContractible_nerve_of_isTerminal Over.mkIdTerminal)⟩
  exact (isWeaklyContractible_iff_of_iso (h₁.isoIsPullback _ _ h₂)).1 hc

private theorem anodyneExtensions_leftAdjoint_unionProd (S : (nerve D).Subcomplex) (d : D)
    (hS : anodyneExtensions (S.preimage (nerveMap (Over.forget d))).ι) {K : SSet.{u}}
    (T : K.Subcomplex) :
    anodyneExtensions ((leftAdjointFunctor.map (Over.homMk (S.unionProd T).ι rfl :
      Over.mk ((S.unionProd T).ι ≫ fst _ _) ⟶ Over.mk (fst (nerve D) K))).app d) := by
  let q := nerveMap (Over.forget d)
  let β : nerve (Over d) ⊗ K ⟶ nerve D ⊗ K := q ▷ K
  have hsq : IsPullback β (fst _ _) (fst (nerve D) K) q := by
    refine ⟨⟨whiskerRight_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ lift s.snd (s.fst ≫ snd _ _)) (fun s ↦ ?_) (fun s ↦ lift_fst _ _)
      fun s m hm hm' ↦ ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc]
        exact s.condition.symm
      · rw [Category.assoc, whiskerRight_snd, lift_snd]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [hm', lift_fst]
      · rw [lift_snd, ← hm, Category.assoc, whiskerRight_snd]
  let e := (isPullback_leftAdjointValue (Over.mk (fst (nerve D) K)) d).isoIsPullback _ _ hsq
  have he : e.hom ≫ β = leftAdjointValueToInput (Over.mk (fst (nerve D) K)) d :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  let U := S.unionProd T
  let f : (Over.mk (U.ι ≫ fst _ _) : Over (nerve D)) ⟶ Over.mk (fst (nerve D) K) :=
    Over.homMk U.ι rfl
  have h := isPullback_leftAdjointFunctor_map f d
  rw [← he] at h
  have hU := isPullback_preimage U β
  have hk := IsPullback.of_right' h hU
  let k := hU.lift _ _ (h.w.trans (Category.assoc _ _ _).symm)
  have : IsIso k := hk.isIso_fst_of_isIso
  let k' := asIso k
  refine (anodyneExtensions.arrow_mk_iso_iff (Arrow.isoMk k' e hk.w)).2 ?_
  exact anodyneExtensions_unionProd_ι' (S.preimage q) T hS

/-- Sections of the relative nerve over `{x} × N(D)` restrict to sections over `{x} × N(J)` by a
trivial Kan fibration. -/
theorem trivialKanFibrations_sectionSpaceRestriction_relativeNerveOver
    (α : ι ⋙ Φ ⟶ F) [Φ.IsRightKanExtension α] [ι.Full] [ι.Faithful] [Mono (nerveMap ι)]
    (hF : IsCovariantInjectivelyFibrant F) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (sectionSpaceRestriction (nerveMap ι) (relativeNerveOverProjection Φ)
      (lift (stdSimplex.isTerminalObj₀.from _ ≫ x) (𝟙 (nerve D)))) := by
  rw [trivialKanFibrations_iff]
  intro n
  let p := relativeNerveOverProjection Φ
  let g : nerve D ⟶ C ⊗ nerve D := lift (stdSimplex.isTerminalObj₀.from _ ≫ x) (𝟙 (nerve D))
  let S := Subcomplex.range (nerveMap ι)
  let r : nerve J ≅ (S : SSet.{u}) := asIso (Subcomplex.toRange (nerveMap ι))
  have hr : r.hom ≫ S.ι = nerveMap ι := Subcomplex.toRange_ι _
  let T := boundary.{u} n
  refine ⟨fun {a c} sq ↦ ?_⟩
  let a' := sectionSpaceHomEquiv p g _ a
  let c' := sectionSpaceHomEquiv p (nerveMap ι ≫ g) _ c
  have hac : nerveMap ι ▷ (T : SSet.{u}) ≫ a'.val = nerve J ◁ T.ι ≫ c'.val := by
    rw [← sectionSpaceHomEquiv_comp_parameter, ← sectionSpaceHomEquiv_comp_restriction, sq.w]
  have hp := Subcomplex.unionProd.isPushout S T
  let k : (S.unionProd T : SSet.{u}) ⟶ relativeNerve (Φ ⋙ Over.forget C) :=
    hp.desc a'.val (r.inv ▷ _ ≫ c'.val) (by
      have h : r.hom ▷ (T : SSet.{u}) ≫ (S : SSet.{u}) ◁ T.ι ≫ r.inv ▷ Δ[n] = nerve J ◁ T.ι := by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight, r.hom_inv_id, id_whiskerRight,
          Category.comp_id]
      rw [← cancel_epi (r.hom ▷ (T : SSet.{u})), ← Category.assoc, ← comp_whiskerRight, hr, hac,
        ← h, Category.assoc, Category.assoc])
  have hk₁ : Subcomplex.unionProd.ι₁ S T ≫ k = a'.val := hp.inl_desc _ _ _
  have hk₂ : Subcomplex.unionProd.ι₂ S T ≫ k = r.inv ▷ _ ≫ c'.val := hp.inr_desc _ _ _
  have hkp : k ≫ p = (S.unionProd T).ι ≫ fst _ _ ≫ g := by
    apply hp.hom_ext
    · rw [← Category.assoc, hk₁, a'.property, Subcomplex.unionProd.ι₁_ι_assoc,
        whiskerLeft_fst_assoc]
    · rw [← Category.assoc, hk₂, Category.assoc, c'.property, Subcomplex.unionProd.ι₂_ι_assoc,
        whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← hr, Category.assoc, r.inv_hom_id_assoc]
  let f : (Over.mk ((S.unionProd T).ι ≫ fst _ _) : Over (nerve D)) ⟶
    Over.mk (fst (nerve D) Δ[n]) := Over.homMk (S.unionProd T).ι rfl
  have hv (j : J) := anodyneExtensions_leftAdjoint_unionProd S (ι.obj j)
    (anodyneExtensions_preimage_range ι j) T
  have hv' (j : J) :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 (hv j)
  have hkp₁ : k ≫ relativeNerveBaseMap Φ =
      (S.unionProd T).ι ≫ stdSimplex.isTerminalObj₀.from _ ≫ x := by
    have h := hkp =≫ fst _ _
    rw [Category.assoc, Category.assoc, Category.assoc, lift_fst] at h
    refine (congrArg (k ≫ ·) (lift_fst _ _)).symm.trans (h.trans ?_)
    rw [← Category.assoc (fst _ _), stdSimplex.isTerminalObj₀.hom_ext (fst _ _ ≫ _)
      (stdSimplex.isTerminalObj₀.from _)]
  have hkp₂ : k ≫ relativeNerveProjection _ = (S.unionProd T).ι ≫ fst _ _ := by
    have h := hkp =≫ snd _ _
    rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, Category.comp_id] at h
    exact (congrArg (k ≫ ·) (lift_snd _ _)).symm.trans h
  obtain ⟨l, hl, hl'⟩ := exists_lift_relativeNerveOverProjection α hF f
    (stdSimplex.isTerminalObj₀.from _ ≫ x) (fun j ↦ (hv' j).1)
    (fun j ↦ covariantHEquivalences_of_const (x := x) _ (stdSimplex.isTerminalObj₀.from _)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
      (hv' j).2)
    (Over.homMk k hkp₂) hkp₁
  have hl₀ : (S.unionProd T).ι ≫ l.left = k := congrArg CommaMorphism.left hl
  have hlp : l.left ≫ p = fst _ _ ≫ g := by
    apply CartesianMonoidalCategory.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (l.left ≫ ·) (lift_fst _ _)).trans
        (hl'.trans ?_))
      rw [Category.assoc, lift_fst, ← Category.assoc]
      exact congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (l.left ≫ ·) (lift_snd _ _)).trans
        ((Over.w l).trans ?_))
      rw [Category.assoc, lift_snd, Category.comp_id]
      rfl
  let s := (sectionSpaceHomEquiv p g _).symm ⟨l.left, hlp⟩
  refine ⟨⟨s, ?_, ?_⟩⟩
  · apply (sectionSpaceHomEquiv p g _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    change _ = a'.val
    rw [← hk₁, ← hl₀]
    rfl
  · apply (sectionSpaceHomEquiv p (nerveMap ι ≫ g) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction, Equiv.apply_symm_apply]
    have h₁ : nerveMap ι ▷ Δ[n] =
        r.hom ▷ Δ[n] ≫ Subcomplex.unionProd.ι₂ S T ≫ (S.unionProd T).ι := by
      rw [Subcomplex.unionProd.ι₂_ι, ← comp_whiskerRight, hr]
    have h₂ : r.hom ▷ Δ[n] ≫ Subcomplex.unionProd.ι₂ S T ≫ k = c'.val := by
      rw [hk₂, ← comp_whiskerRight_assoc, r.hom_inv_id, id_whiskerRight, Category.id_comp]
    exact (congrArg (· ≫ l.left) h₁).trans
      ((congrArg (fun t ↦ r.hom ▷ Δ[n] ≫ Subcomplex.unionProd.ι₂ S T ≫ t) hl₀).trans h₂)

end

end HigherToposTheory
