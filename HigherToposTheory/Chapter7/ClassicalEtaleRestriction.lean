module

import HigherToposTheory.Chapter7.ConnectedAffineEtaleBasis
import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
public import HigherToposTheory.Chapter7.EtaleConnectedSimplicialRealization
import all HigherToposTheory.Chapter1.BisimplicialMatchingLimits
import Mathlib.CategoryTheory.RestrictedYoneda
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! Private prototype for restricting the actual classical étale stages to the small site. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

noncomputable section

variable (X : Scheme.{u})

private abbrev restrictRepresentables : X.Etale ⥤ (Site X)ᵒᵖ ⥤ Type u :=
  Presheaf.restrictedYoneda (inclusion X)

private theorem preservesMatchingLimits : PreservesLimits (restrictRepresentables X) := by
  unfold restrictRepresentables Presheaf.restrictedYoneda
  infer_instance

private def terminalRestriction :
    (restrictRepresentables X).obj (Scheme.Etale.mk (𝟙 X)) ≅ yoneda.obj (⊤_ (Site X)) :=
  NatIso.ofComponents (fun T =>
    (Equiv.trans
      ((Iso.homCongr (Iso.refl ((inclusion X).obj T.unop)) (terminalIso X).symm))
      ((Functor.FullyFaithful.ofFullyFaithful (inclusion X)).homEquiv.symm)).toIso) (by
    intro A B f
    ext g
    exact terminalIsTerminal.hom_ext _ _)

private abbrev restrictLevels (V : SimplicialObject X.Etale) :
    SimplicialObject ((Site X)ᵒᵖ ⥤ Type u) :=
  V ⋙ restrictRepresentables X

private abbrev restrictSimplicial (V : SimplicialObject X.Etale) :
    (Site X)ᵒᵖ ⥤ SSet.{u} :=
  (restrictLevels X V).flip

private def restrictAugmentation {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X))) :
    restrictSimplicial X V ⟶ HypercoverFiniteRefinement.representableSSet (⊤_ (Site X)) :=
  (flipFunctor _ _ _).map (Functor.whiskerRight a (restrictRepresentables X) ≫
    (Functor.const _).map (terminalRestriction X).hom)

private theorem restrictAugmentation_app {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)))
    (T : Site X) (n : SimplexCategoryᵒᵖ)
    (s : (inclusion X).obj T ⟶ V.obj n) :
    ((restrictAugmentation X a).app (op T)).app n s =
      ((terminalRestriction X).hom.app (op T)) (s ≫ a.app n) :=
  rfl

private theorem imageSieve_restrictRepresentables {Y Z : X.Etale} (f : Y ⟶ Z)
    {T : Site X} (a : (inclusion X).obj T ⟶ Z) :
    Presheaf.imageSieve ((restrictRepresentables X).map f) a =
      ((Sieve.generate (Presieve.singleton f)).pullback a).functorPullback (inclusion X) := by
  ext W g
  change (∃ b : (inclusion X).obj W ⟶ Y, b ≫ f = (inclusion X).map g ≫ a) ↔
    Sieve.generate (Presieve.singleton f) ((inclusion X).map g ≫ a)
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨Y, b, f, Presieve.singleton_self f, hb⟩
  · rintro ⟨Y', b, q, hq, h⟩
    cases hq
    exact ⟨b, h⟩

private theorem isLocallySurjective_of_cover {Y Z : X.Etale} (f : Y ⟶ Z)
    (hf : Sieve.generate (Presieve.singleton f) ∈ X.smallEtaleTopology Z) :
    Presheaf.IsLocallySurjective (topology X) ((restrictRepresentables X).map f) :=
  ⟨fun a => by
    rw [imageSieve_restrictRepresentables]
    exact Functor.cover_lift (inclusion X) (topology X) X.smallEtaleTopology
      (X.smallEtaleTopology.pullback_stable a hf)⟩

private theorem cover_iff_surjective {Y Z : X.Etale} (f : Y ⟶ Z) :
    Sieve.generate (Presieve.singleton f) ∈ X.smallEtaleTopology Z ↔
      Function.Surjective f.left := by
  have he : Sieve.ofArrows (fun _ : PUnit.{1} => Y) (fun _ => f) =
      Sieve.generate (Presieve.singleton f) := by simp [Sieve.ofArrows, Presieve.ofArrows_pUnit]
  rw [← he, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  rw [Set.iUnion_const, Set.range_eq_univ]

private theorem isLocallySurjective_of_surjective {Y Z : X.Etale} (f : Y ⟶ Z)
    (hf : Function.Surjective f.left) :
    Presheaf.IsLocallySurjective (topology X) ((restrictRepresentables X).map f) :=
  isLocallySurjective_of_cover X f ((cover_iff_surjective X f).2 hf)

private theorem exists_connectedAffine_actual_cover [IsLocallyNoetherian X] (Y : X.Etale) :
    ∃ (I : Type u) (U : I → Site X) (g : ∀ i, (inclusion X).obj (U i) ⟶ Y),
      (∀ i, connectedAffine X (U i)) ∧
        Sieve.ofArrows (fun i => (inclusion X).obj (U i)) g ∈ X.smallEtaleTopology Y := by
  choose A g hA hg using fun y : Y.left => exists_connectedAffine_site_chart Y y
  refine ⟨Y.left, fun y => (affineInclusion X).obj (A y), g, hA, ?_⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff g).2
  exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y, hg y⟩

private theorem exists_connectedAffine_lifts [IsLocallyNoetherian X]
    {Y Z A : X.Etale} (f : Y ⟶ Z) (hf : Function.Surjective f.left) (a : A ⟶ Z) :
    ∃ (I : Type u) (U : I → Site X) (g : ∀ i, (inclusion X).obj (U i) ⟶ A)
      (b : ∀ i, (inclusion X).obj (U i) ⟶ Y),
      (∀ i, connectedAffine X (U i)) ∧
        Sieve.ofArrows (fun i => (inclusion X).obj (U i)) g ∈ X.smallEtaleTopology A ∧
        ∀ i, b i ≫ f = g i ≫ a := by
  let P := pullback f a
  let p : P ⟶ A := pullback.snd f a
  let q : P ⟶ Y := pullback.fst f a
  have hp : Function.Surjective p.left := by
    apply (cover_iff_surjective X p).1
    have he : Sieve.generate (Presieve.singleton p) =
        (Sieve.generate (Presieve.singleton f)).pullback a := by
      simpa only [Sieve.ofArrows, Presieve.ofArrows_pUnit] using
        (Sieve.ofArrows_eq_pullback_of_isPullback (fun _ : PUnit.{1} => f)
          (g := a) (p₁ := fun _ => p) (p₂ := fun _ => q)
          (fun _ => (IsPullback.of_hasPullback f a).flip))
    rw [he]
    exact X.smallEtaleTopology.pullback_stable a ((cover_iff_surjective X f).2 hf)
  obtain ⟨I, U, t, hU, ht⟩ := exists_connectedAffine_actual_cover X P
  refine ⟨I, U, fun i => t i ≫ p, fun i => t i ≫ q, hU, ?_, ?_⟩
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at ht ⊢
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨y, rfl⟩ := hp z
    have hy : y ∈ ⋃ i, Set.range (t i).left := ht ▸ Set.mem_univ y
    obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_iUnion.2 ⟨i, v, rfl⟩
  · intro i
    simp only [Category.assoc, q, p, pullback.condition]

private theorem exists_connectedAffine_site_lifts [IsLocallyNoetherian X]
    {Y Z : X.Etale} (f : Y ⟶ Z) (hf : Function.Surjective f.left)
    {T : Site X} (a : (inclusion X).obj T ⟶ Z) :
    ∃ (I : Type u) (U : I → Site X) (g : ∀ i, U i ⟶ T)
      (b : ∀ i, (inclusion X).obj (U i) ⟶ Y),
      (∀ i, connectedAffine X (U i)) ∧ Sieve.ofArrows U g ∈ topology X T ∧
        ∀ i, b i ≫ f = (inclusion X).map (g i) ≫ a := by
  obtain ⟨I, U, t, b, hU, ht, hb⟩ := exists_connectedAffine_lifts X f hf a
  let g (i : I) := (inclusion X).preimage (t i)
  have hg (i : I) : (inclusion X).map (g i) = t i := (inclusion X).map_preimage _
  refine ⟨I, U, g, b, hU, ?_, fun i => (hg i).symm ▸ hb i⟩
  rw [mem_topology_iff, Sieve.functorPushforward_ofArrows]
  simpa only [hg] using ht

private theorem exists_connectedAffine_lift_at_point [IsLocallyNoetherian X]
    {Y Z A : X.Etale} (f : Y ⟶ Z) (hf : Function.Surjective f.left)
    (a : A ⟶ Z) (x : A.left) :
    ∃ (T : Site X) (g : (inclusion X).obj T ⟶ A) (b : (inclusion X).obj T ⟶ Y),
      connectedAffine X T ∧ x ∈ Set.range g.left ∧ b ≫ f = g ≫ a := by
  obtain ⟨I, U, g, b, hU, hg, hb⟩ := exists_connectedAffine_lifts X f hf a
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hg
  have hx : x ∈ ⋃ i, Set.range (g i).left := hg ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  exact ⟨U i, g i, b i, hU i, hi, hb i⟩

open BisimplicialReedy (R FaceIndex boundaryEval)
open LeanFormalizations.CompleteSegalSpaces (matchingObject)

private abbrev MatchingCone (V : SimplicialObject X.Etale) (n : ℕ) :=
  LimitCone (R.matchingDiagram V (op ⦋n⦌))

private abbrev matchingCover {V : SimplicialObject X.Etale} {n : ℕ}
    (M : MatchingCone X V n) : V.obj (op ⦋n⦌) ⟶ M.cone.pt :=
  M.isLimit.lift (R.matchingCone V (op ⦋n⦌))

private abbrev constantSections (T : Site X) : X.Etale ⥤ SSet.{u} :=
  (restrictRepresentables X ⋙ (evaluation _ _).obj (op T)) ⋙ Functor.const _

private def matchingToWeighted {V : SimplicialObject X.Etale} {n : ℕ}
    (M : MatchingCone X V n) (T : Site X) :
    (constantSections X T).obj M.cone.pt ≅ matchingObject (V ⋙ constantSections X T) n := by
  let F := constantSections X T
  let : PreservesLimits (restrictRepresentables X) := preservesMatchingLimits X
  have hF : PreservesLimits F := by dsimp [F, constantSections]; infer_instance
  let : PreservesLimitsOfSize.{0, 0} F := preservesSmallestLimits_of_preservesLimits F
  let c : LimitCone (BisimplicialReedy.literalMatchingDiagram (V ⋙ F) n) :=
    ⟨F.mapCone M.cone, isLimitOfPreserves F M.isLimit⟩
  exact (limit.isoLimitCone c).symm ≪≫ BisimplicialReedy.literalMatchingIso (V ⋙ F) n

private theorem matchingToWeighted_proj {V : SimplicialObject X.Etale} {n : ℕ}
    (M : MatchingCone X V n) (T : Site X) (i : FaceIndex n) :
    (matchingToWeighted X M T).hom ≫
        BisimplicialReedy.boundaryProjection (V ⋙ constantSections X T) i =
      (constantSections X T).map (M.cone.π.app i) := by
  dsimp only [matchingToWeighted, Iso.trans_hom, Iso.symm_hom]
  erw [Category.assoc, BisimplicialReedy.literalMatchingIso_hom_projection,
    limit.isoLimitCone_inv_π]
  rfl

private def matchingBoundary {V : SimplicialObject X.Etale} {n : ℕ}
    (M : MatchingCone X V n) (T : Site X) :
    ((inclusion X).obj T ⟶ M.cone.pt) ≃
      ((∂Δ[n] : SSet.{u}) ⟶ (restrictSimplicial X V).obj (op T)) :=
  (((evaluation _ _).obj (op ⦋0⦌)).mapIso (matchingToWeighted X M T)).toEquiv

private theorem matchingBoundary_eval {V : SimplicialObject X.Etale} {n : ℕ}
    (M : MatchingCone X V n) (T : Site X) (s : (inclusion X).obj T ⟶ M.cone.pt)
    (i : FaceIndex n) :
    boundaryEval (matchingBoundary X M T s) i = s ≫ M.cone.π.app i :=
  congrArg (fun f => f.app (op ⦋0⦌) s) (matchingToWeighted_proj X M T i)

private theorem matchingBoundary_ext {V : SimplicialObject X.Etale} {n : ℕ}
    (M : MatchingCone X V n) (T : Site X)
    {s t : (∂Δ[n] : SSet.{u}) ⟶ (restrictSimplicial X V).obj (op T)}
    (h : ∀ i : FaceIndex n, boundaryEval s i = boundaryEval t i) : s = t := by
  obtain ⟨s, rfl⟩ := (matchingBoundary X M T).surjective s
  obtain ⟨t, rfl⟩ := (matchingBoundary X M T).surjective t
  apply congrArg (matchingBoundary X M T)
  apply M.isLimit.hom_ext
  intro i
  exact (matchingBoundary_eval X M T s i).symm.trans
    ((h i).trans (matchingBoundary_eval X M T t i))

private theorem boundaryEval_simplex {V : SimplicialObject X.Etale} {n : ℕ}
    (T : Site X) (s : (inclusion X).obj T ⟶ V.obj (op ⦋n⦌)) (i : FaceIndex n) :
    boundaryEval ((SSet.boundary n).ι ≫
        (SSet.yonedaEquiv (X := (restrictSimplicial X V).obj (op T))).symm s :
        (∂Δ[n] : SSet.{u}) ⟶ (restrictSimplicial X V).obj (op T)) i =
      s ≫ V.map i.obj.hom := by
  change ((SSet.yonedaEquiv (X := (restrictSimplicial X V).obj (op T))).symm s).app _
    ((BisimplicialReedy.boundaryFace i).val) = _
  rw [SSet.yonedaEquiv_symm_app]
  rfl

private theorem strictLocalAcyclic_of_matchingCovers {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)))
    (M : ∀ n, MatchingCone X V n)
    (hM : ∀ n, Function.Surjective (matchingCover X (M n)).left) :
    StrictLocalLifting.StrictLocalAcyclic (topology X) (restrictAugmentation X a) := by
  intro n
  apply (StrictLocalLifting.locallyLift_iff_exists _ _ _).2
  intro T boundary bottom _
  let m := (matchingBoundary X (M n) T).symm boundary
  have hm : matchingBoundary X (M n) T m = boundary :=
    (matchingBoundary X (M n) T).apply_symm_apply _
  let p := matchingCover X (M n)
  let := isLocallySurjective_of_surjective X p (hM n)
  refine ⟨_, Presheaf.imageSieve_mem (topology X) ((restrictRepresentables X).map p) m, ?_⟩
  intro W g hg
  obtain ⟨s, hs⟩ : ∃ s : (inclusion X).obj W ⟶ V.obj (op ⦋n⦌),
      s ≫ p = (inclusion X).map g ≫ m := hg
  refine ⟨SSet.yonedaEquiv.symm s, ?_, ?_⟩
  · apply matchingBoundary_ext X (M n) W
    intro i
    rw [boundaryEval_simplex]
    have hface := matchingBoundary_eval X (M n) T m i
    rw [hm] at hface
    change s ≫ V.map i.obj.hom = (inclusion X).map g ≫ boundaryEval boundary i
    let π : (M n).cone.pt ⟶ V.obj i.obj.right := (M n).cone.π.app i
    have hπ : p ≫ π = V.map i.obj.hom :=
      (M n).isLimit.fac (R.matchingCone V (op ⦋n⦌)) i
    calc
      s ≫ V.map i.obj.hom = s ≫ (p ≫ π) :=
        congrArg (s ≫ ·) hπ.symm
      _ = (s ≫ p) ≫ π := (Category.assoc _ _ _).symm
      _ = ((inclusion X).map g ≫ m) ≫ π := congrArg (· ≫ π) hs
      _ = (inclusion X).map g ≫ boundaryEval boundary i :=
        (Category.assoc _ _ _).trans (congrArg ((inclusion X).map g ≫ ·) hface.symm)
  · apply SSet.yonedaEquiv.injective
    exact terminalIsTerminal.hom_ext _ _

private def etaleTerminal : IsTerminal (Scheme.Etale.mk (𝟙 X)) :=
  (((terminalIsTerminal (C := Site X)).isTerminalObj (inclusion X) _).ofIso (terminalIso X))

private def degreeZeroMatchingCone (V : SimplicialObject X.Etale) : MatchingCone X V 0 := by
  let : IsEmpty (FaceIndex 0) := ⟨fun i => by
    let x := (BisimplicialReedy.boundaryFace.{0} i).val
    have h : x ∈ (SSet.boundary.{0} 0).obj i.obj.right :=
      (BisimplicialReedy.boundaryFace.{0} i).property
    simp only [SSet.boundary_zero, Subfunctor.bot_obj, Set.mem_empty_iff_false] at h⟩
  let c : Cone (R.matchingDiagram V (op ⦋0⦌)) :=
    { pt := Scheme.Etale.mk (𝟙 X)
      π :=
        { app := fun i => False.elim (isEmptyElim i)
          naturality := fun i _ _ => False.elim (isEmptyElim i) } }
  exact ⟨c, (isLimitEquivIsTerminalOfIsEmpty _ c).symm (etaleTerminal X)⟩

private theorem matchingCover_zero_eq_augmentation {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X))) :
    matchingCover X (degreeZeroMatchingCone X V) = a.app (op ⦋0⦌) :=
  (etaleTerminal X).hom_ext _ _

private theorem strictLocalAcyclic_of_augmentedMatchingCovers {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)))
    (h₀ : Function.Surjective (a.app (op ⦋0⦌)).left)
    (M : ∀ n, MatchingCone X V (n + 1))
    (hM : ∀ n, Function.Surjective (matchingCover X (M n)).left) :
    StrictLocalLifting.StrictLocalAcyclic (topology X) (restrictAugmentation X a) := by
  let cones (n : ℕ) : MatchingCone X V n :=
    Nat.casesOn n (degreeZeroMatchingCone X V) M
  apply strictLocalAcyclic_of_matchingCovers X a cones
  intro n
  cases n with
  | zero =>
    change Function.Surjective (matchingCover X (degreeZeroMatchingCone X V)).left
    rwa [matchingCover_zero_eq_augmentation X a]
  | succ n => exact hM n

open SplitHypercoverResolution.ChartRestricted

private theorem exists_connectedAffine_split_refinement [IsLocallyNoetherian X]
    {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)))
    (h₀ : Function.Surjective (a.app (op ⦋0⦌)).left)
    (M : ∀ n, MatchingCone X V (n + 1))
    (hM : ∀ n, Function.Surjective (matchingCover X (M n)).left) :
    ∃ (b : EtaleSchemeComponents.ConnectedAffineSplitEtaleIndex X)
      (r : b.obj.obj.left ⟶ restrictSimplicial X V),
      StrictLocalLifting.StrictLocalAcyclic (topology X) r ∧
        r ≫ restrictAugmentation X a = b.obj.obj.hom := by
  let B := restrictSimplicial X V
  let P := connectedAffine X
  let r := toBase P B
  have hq := strictLocalAcyclic_of_augmentedMatchingCovers X a h₀ M hM
  let b : EtaleSchemeComponents.ConnectedAffineSplitEtaleIndex X :=
    ⟨HypercoverIndex.ofAugmentation (HypercoverIndex.ObjectClass.split (topology X) _)
      (r ≫ restrictAugmentation X a)
      (isSplitHypercover_toBase P (topology X) _ hq), resolution_generated P B⟩
  exact ⟨b, r, toBase_local P (topology X) B, rfl⟩

open EtaleSchemeComponents

private def chartReadback {A : FormalCoproduct.{u} (Site X)} {Y : X.Etale}
    (r : FormalCoproduct.yoneda.obj A ⟶ (restrictRepresentables X).obj Y) :
    (realize X).obj A ⟶ Y :=
  Sigma.desc fun i => CategoryTheory.yonedaEquiv
    (Sigma.ι (fun j => yoneda.obj (A.obj j)) i ≫ r)

private theorem chartReadback_ι {A : FormalCoproduct.{u} (Site X)} {Y : X.Etale}
    (r : FormalCoproduct.yoneda.obj A ⟶ (restrictRepresentables X).obj Y) (i : A.I) :
    Sigma.ι (fun j => (inclusion X).obj (A.obj j)) i ≫ chartReadback X r =
      CategoryTheory.yonedaEquiv (Sigma.ι (fun j => yoneda.obj (A.obj j)) i ≫ r) :=
  Sigma.ι_comp_desc _ i

private theorem chartReadback_naturality {A B : FormalCoproduct.{u} (Site X)} {Y Z : X.Etale}
    (d : A ⟶ B) (f : Y ⟶ Z)
    (r : FormalCoproduct.yoneda.obj A ⟶ (restrictRepresentables X).obj Y)
    (s : FormalCoproduct.yoneda.obj B ⟶ (restrictRepresentables X).obj Z)
    (h : FormalCoproduct.yoneda.map d ≫ s = r ≫ (restrictRepresentables X).map f) :
    (realize X).map d ≫ chartReadback X s = chartReadback X r ≫ f := by
  apply Sigma.hom_ext
  intro i
  erw [← Category.assoc, realize_map_chart, Category.assoc, chartReadback_ι,
    ← Category.assoc, chartReadback_ι]
  have e := congrArg (fun k => CategoryTheory.yonedaEquiv
    (Sigma.ι (fun j => yoneda.obj (A.obj j)) i ≫ k)) h
  erw [← Category.assoc, yoneda_map_chart, Category.assoc, ← Category.assoc
    (Sigma.ι (fun j => yoneda.obj (A.obj j)) i) r,
    ← CategoryTheory.yonedaEquiv_naturality, CategoryTheory.yonedaEquiv_comp] at e
  exact e

private abbrev formalRefinement {V : SimplicialObject X.Etale}
    (b : ConnectedAffineSplitEtaleIndex X) (r : b.obj.obj.left ⟶ restrictSimplicial X V) :
    (formalStages (topology X) (⊤_ (Site X))).obj b.obj ⋙ FormalCoproduct.yoneda ⟶
      restrictLevels X V :=
  ((formalStagesYonedaIso (topology X) (⊤_ (Site X))).app b.obj).hom ≫
    (flipFunctor _ _ _).map r

private def actualRefinement {V : SimplicialObject X.Etale}
    (b : ConnectedAffineSplitEtaleIndex X) (r : b.obj.obj.left ⟶ restrictSimplicial X V) :
    (connectedSplitSchemeDiagram X).obj b ⟶ V where
  app n := chartReadback X ((formalRefinement X b r).app n)
  naturality _ _ d :=
    chartReadback_naturality X (((formalStages (topology X) _).obj b.obj).map d) (V.map d)
      _ _ ((formalRefinement X b r).naturality d)

private theorem actualRefinement_ι {V : SimplicialObject X.Etale}
    (b : ConnectedAffineSplitEtaleIndex X) (r : b.obj.obj.left ⟶ restrictSimplicial X V)
    (n : SimplexCategoryᵒᵖ) (i : (((formalStages (topology X) _).obj b.obj).obj n).I) :
    Sigma.ι (fun j => (inclusion X).obj
      ((((formalStages (topology X) _).obj b.obj).obj n).obj j)) i ≫
        (actualRefinement X b r).app n =
      CategoryTheory.yonedaEquiv
        (Sigma.ι (fun j => yoneda.obj
          ((((formalStages (topology X) _).obj b.obj).obj n).obj j)) i ≫
          (formalRefinement X b r).app n) :=
  chartReadback_ι X _ i

public def canonicalAugmentation (V : SimplicialObject X.Etale) :
    V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)) where
  app n := (etaleTerminal X).from (V.obj n)
  naturality _ _ _ := (etaleTerminal X).hom_ext _ _

private theorem actualRefinement_augmentation {V : SimplicialObject X.Etale}
    (b : ConnectedAffineSplitEtaleIndex X) (r : b.obj.obj.left ⟶ restrictSimplicial X V)
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X))) :
    actualRefinement X b r ≫ a = canonicalAugmentation X ((connectedSplitSchemeDiagram X).obj b) :=
  NatTrans.ext (by funext _; exact (etaleTerminal X).hom_ext _ _)

private theorem exists_actual_chart_refinement [IsLocallyNoetherian X]
    {V : SimplicialObject X.Etale}
    (a : V ⟶ (Functor.const _).obj (Scheme.Etale.mk (𝟙 X)))
    (h₀ : Function.Surjective (a.app (op ⦋0⦌)).left)
    (M : ∀ n, MatchingCone X V (n + 1))
    (hM : ∀ n, Function.Surjective (matchingCover X (M n)).left) :
    ∃ (b : ConnectedAffineSplitEtaleIndex X)
      (r : b.obj.obj.left ⟶ restrictSimplicial X V),
      StrictLocalLifting.StrictLocalAcyclic (topology X) r ∧
        r ≫ restrictAugmentation X a = b.obj.obj.hom ∧
        actualRefinement X b r ≫ a =
          canonicalAugmentation X ((connectedSplitSchemeDiagram X).obj b) := by
  obtain ⟨b, r, hr, he⟩ := exists_connectedAffine_split_refinement X a h₀ M hM
  exact ⟨b, r, hr, he, actualRefinement_augmentation X b r a⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
