module

public import HigherToposTheory.Chapter5.RealizedLastHornEndpoint
import HigherToposTheory.Chapter5.TopologicalNerveSpherePostcomposition
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import Mathlib.Topology.Compactification.StoneCech
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.GeometricRealizationUniverse
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts

/-!
# Filtered topological categories and their nerves

[HTT Proposition 5.3.1.15, printed pp. 384–385](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=402)
holds with independent universes for the objects and the mapping spaces. The
common-universe proof applies after enlarging both universes. The enlarged CG
mapping spaces keep their original topology via `ULift`. A compact Hausdorff
test map into a small space has the same image on a small compact Hausdorff test
space, obtained from the Stone–Čech compactification of a discrete set of
representatives. This gives the weak Hausdorff and binary product comparisons
needed for the lift. The singular comparison uses the standard topological
simplex homeomorphism and the existing lifted simplicial enrichment comparison.
-/

public section

open CategoryTheory CategoryTheory.Limits EnrichedCategory MonoidalCategory Opposite
open scoped Topology MonoidalCategory Simplicial

set_option backward.isDefEq.respectTransparency false

universe u v w

namespace HigherToposTheory.TopologicalCategory

noncomputable section

-- Extend a chosen set of representatives in the compact Hausdorff source.
-- The resulting test map has exactly the same image in the small target.
private theorem small_test_image {X : Type u} [TopologicalSpace X]
    (K : CompHaus.{max u v}) (f : C(K, X)) :
    ∃ (L : CompHaus.{u}) (g : C(L, K)), Set.range (f.comp g) = Set.range f := by
  classical
  let S := ↥(Set.range f)
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  let r (x : S) : K := Classical.choose x.prop
  have hr : Continuous r := continuous_of_discreteTopology
  let L := CompHaus.of (StoneCech S)
  let g : C(L, K) := ⟨stoneCechExtend hr, continuous_stoneCechExtend hr⟩
  refine ⟨L, g, Set.Subset.antisymm (Set.range_comp_subset_range g f) ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ⟨stoneCechUnit (⟨f x, x, rfl⟩ : S), ?_⟩
  change f (stoneCechExtend hr (stoneCechUnit _)) = f x
  rw [stoneCechExtend_stoneCechUnit]
  exact Classical.choose_spec (Exists.intro x rfl : f x ∈ Set.range f)

private theorem lift_compactlyGenerated (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] : UCompactlyGeneratedSpace.{max u v} (ULift.{v} X) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Y t f h
  have hf : Continuous (f ∘ ULift.up) := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro K g
    let L := CompHaus.of (ULift.{v} K)
    let l : C(L, ULift.{v} X) :=
      ⟨fun x => ULift.up (g x.down), continuous_uliftUp.comp (g.continuous.comp continuous_uliftDown)⟩
    exact (h L l).comp continuous_uliftUp
  exact hf.comp continuous_uliftDown

private theorem lift_weakHausdorff {X : Type u} [TopologicalSpace X] (h : IsWeakHausdorff X) :
    IsWeakHausdorff (ULift.{v} X) := by
  intro K f
  let f₀ : C(K, X) := ⟨fun x => (f x).down, continuous_uliftDown.comp f.continuous⟩
  obtain ⟨L, g, hg⟩ := small_test_image K f₀
  have H := h L (f₀.comp g)
  rw [hg] at H
  convert H.preimage (continuous_uliftDown : Continuous (ULift.down : ULift.{v} X → X)) using 1
  ext x
  change (∃ y, f y = x) ↔ (∃ y, (f y).down = x.down)
  exact ⟨fun ⟨y, e⟩ => ⟨y, congrArg ULift.down e⟩, fun ⟨y, e⟩ => ⟨y, ULift.ext e⟩⟩

private def cgLift : CompactlyGeneratedWeakHausdorff.{u} ⥤ CompactlyGeneratedWeakHausdorff.{max u v} where
  obj X := ObjectProperty.FullSubcategory.mk
    { toTop := TopCat.of (ULift.{v} X.obj)
      is_compactly_generated := lift_compactlyGenerated.{u, v} X.obj }
    (lift_weakHausdorff X.property)
  map f := cgHom ⟨fun x => ULift.up (cgMap f x.down),
    continuous_uliftUp.comp ((cgMap f).continuous.comp continuous_uliftDown)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem continuous_big_test_to_compactGeneration {X : Type u} [TopologicalSpace X]
    (hX : IsWeakHausdorff X) (K : CompHaus.{max u v}) (f : C(K, X)) :
    Continuous[K.toTop.str, TopologicalSpace.compactlyGenerated.{u} X] f := by
  obtain ⟨L, g, hg⟩ := small_test_image K f
  let S := ↥(Set.range f)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_range f.continuous)
  let : T2Space S := by
    change T2Space ↥(Set.range f)
    rw [← hg]
    exact hX.t2Space_range L (f.comp g)
  let A := CompHaus.of S
  let j : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  exact @Continuous.comp K S X K.toTop.str (inferInstance : TopologicalSpace S)
    (TopologicalSpace.compactlyGenerated.{u} X) (fun x => ⟨f x, Set.mem_range_self x⟩) Subtype.val
    (test_continuous_into_compactGeneration A j) (f.continuous.subtype_mk _)

private def liftPair {X Y : CompactlyGeneratedWeakHausdorff.{u}}
    {Z : CompactlyGeneratedWeakHausdorff.{max u v}}
    (f : Z ⟶ cgLift.{u, v}.obj X) (g : Z ⟶ cgLift.{u, v}.obj Y) :
    Z ⟶ cgLift.{u, v}.obj (cgProduct X Y) :=
  cgHom ⟨fun z => ULift.up ((cgMap f z).down, (cgMap g z).down), by
    apply continuous_uliftUp.comp
    apply continuous_from_uCompactlyGeneratedSpace
    intro K h
    let f₀ : C(K, X.obj) :=
      ⟨fun x => (cgMap f (h x)).down, continuous_uliftDown.comp ((cgMap f).continuous.comp h.continuous)⟩
    let g₀ : C(K, Y.obj) :=
      ⟨fun x => (cgMap g (h x)).down, continuous_uliftDown.comp ((cgMap g).continuous.comp h.continuous)⟩
    exact continuous_big_test_to_compactGeneration (X.property.prod Y.property) K (f₀.prodMk g₀)⟩

private def liftFan (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    BinaryFan (cgLift.{u, v}.obj X) (cgLift.{u, v}.obj Y) :=
  BinaryFan.mk (cgLift.{u, v}.map (cgBinaryFan X Y).fst) (cgLift.{u, v}.map (cgBinaryFan X Y).snd)

private def liftFanIsLimit (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    IsLimit (liftFan.{u, v} X Y) := by
  refine BinaryFan.IsLimit.mk _ liftPair (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro W f g m h₁ h₂
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro w
  apply ULift.ext
  exact Prod.ext (congrArg (fun h : W ⟶ cgLift.{u, v}.obj X => (cgMap h w).down) h₁)
    (congrArg (fun h : W ⟶ cgLift.{u, v}.obj Y => (cgMap h w).down) h₂)

private instance (X Y : CompactlyGeneratedWeakHausdorff.{u}) :
    PreservesLimit (pair X Y) cgLift.{u, v} := by
  apply preservesLimit_of_preserves_limit_cone (cgBinaryFanIsLimit X Y)
  exact (isLimitMapConeBinaryFanEquiv cgLift.{u, v} (cgBinaryFan X Y).fst
    (cgBinaryFan X Y).snd).symm (liftFanIsLimit X Y)

private def liftPointTerminal : IsTerminal (cgLift.{u, v}.obj cgPoint) :=
  IsTerminal.ofUniqueHom
    (fun W => cgHom (ContinuousMap.const W.obj (ULift.up PUnit.unit)))
    (fun _ _ => by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro _
      exact @Subsingleton.elim (ULift.{v} PUnit.{u + 1}) _ _ _)

private instance : PreservesLimit (Functor.empty.{0} (CompactlyGeneratedWeakHausdorff.{u})) cgLift.{u, v} := by
  apply preservesLimit_of_preserves_limit_cone cgPointIsTerminal
  exact (isLimitMapConeEmptyConeEquiv _ _).symm liftPointTerminal

private instance : PreservesLimitsOfShape (Discrete WalkingPair) cgLift.{u, v} := by
  let (f : WalkingPair → CompactlyGeneratedWeakHausdorff.{u}) :
      PreservesLimit (Discrete.functor f) cgLift.{u, v} :=
    preservesLimit_of_iso_diagram cgLift
      (show pair (f WalkingPair.left) (f WalkingPair.right) ≅ Discrete.functor f from
        Discrete.natIso fun ⟨i⟩ => by cases i <;> exact Iso.refl _)
  exact preservesLimitsOfShape_of_discrete _

private instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) cgLift.{u, v} := by
  let (f : PEmpty.{1} → CompactlyGeneratedWeakHausdorff.{u}) :
      PreservesLimit (Discrete.functor f) cgLift.{u, v} :=
    preservesLimit_of_iso_diagram cgLift
      (show Functor.empty.{0} CompactlyGeneratedWeakHausdorff.{u} ≅ Discrete.functor f from
        Discrete.natIso fun ⟨i⟩ => PEmpty.elim i)
  exact preservesLimitsOfShape_of_discrete _

private instance : PreservesFiniteProducts cgLift.{u, v} :=
  PreservesFiniteProducts.of_preserves_binary_and_terminal _

private instance : cgLift.{u, v}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

private def cgLiftFullyFaithful : cgLift.{u, v}.FullyFaithful where
  preimage f := cgHom ⟨fun x => (cgMap f (ULift.up x)).down,
    continuous_uliftDown.comp ((cgMap f).continuous.comp continuous_uliftUp)⟩

private def cgSimplexLiftIso (n : SimplexCategory) :
    cgSimplex.{max u v}.obj n ≅ cgLift.{u, v}.obj (cgSimplex.{u}.obj n) :=
  cgForgetToTopFullyFaithful.preimageIso (topSimplexULiftIso.{u, v}.app n)

private def precomposeIso {D : Type*} [Category D] {X Y : D} (e : X ≅ Y) (Z : D) :
    (Y ⟶ Z) ≃ (X ⟶ Z) where
  toFun f := e.hom ≫ f
  invFun f := e.inv ≫ f
  left_inv f := e.inv_hom_id_assoc f
  right_inv f := e.hom_inv_id_assoc f

private def cgSingularLiftIso :
    cgSingular.{u} ⋙ SSet.uliftFunctor.{v, u} ≅ cgLift.{u, v} ⋙ cgSingular.{max u v} :=
  NatIso.ofComponents (fun X =>
    NatIso.ofComponents (fun q =>
      (show ULift.{v} (ULift.{0} (cgSimplex.{u}.obj q.unop ⟶ X)) ≃
          ULift.{0} (cgSimplex.{max u v}.obj q.unop ⟶ cgLift.{u, v}.obj X) from
        Equiv.ulift.trans <| Equiv.ulift.trans <| cgLiftFullyFaithful.homEquiv.trans <|
          (precomposeIso (cgSimplexLiftIso q.unop) (cgLift.{u, v}.obj X)).trans Equiv.ulift.symm).toIso)
      (by intros; rfl))
    (by intros; rfl)

private theorem cgLift_μ_value (X Y : CompactlyGeneratedWeakHausdorff.{u})
    (s : (cgLift.{u, v}.obj X).obj) (t : (cgLift.{u, v}.obj Y).obj) :
    cgMap (Functor.LaxMonoidal.μ cgLift.{u, v} X Y) (s, t) = ULift.up (s.down, t.down) := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg (fun f : (cgLift.{u, v}.obj X ⊗ cgLift.{u, v}.obj Y) ⟶ cgLift.{u, v}.obj X =>
      (cgMap f (s, t)).down) (Functor.Monoidal.μ_fst cgLift X Y)
  · exact congrArg (fun f : (cgLift.{u, v}.obj X ⊗ cgLift.{u, v}.obj Y) ⟶ cgLift.{u, v}.obj Y =>
      (cgMap f (s, t)).down) (Functor.Monoidal.μ_snd cgLift X Y)

private def liftHomEnrichment (C : TopologicalCategory.{u,w}) : TopologicalCategory.{max u v,w} :=
  { Obj := TransportEnrichment cgLift.{u, v} C, enrichment := inferInstance }

private theorem lift_composePoints (C : TopologicalCategory.{u,w}) {a b c : C}
    (s : homSpace (C := liftHomEnrichment.{u, v, w} C) a b)
    (t : homSpace (C := liftHomEnrichment.{u, v, w} C) b c) :
    composePoints (C := liftHomEnrichment.{u, v, w} C) s t = ULift.up (composePoints s.down t.down) := by
  change cgMap (cgLift.{u, v}.map (eComp CompactlyGeneratedWeakHausdorff.{u} a b c))
      (cgMap (Functor.LaxMonoidal.μ cgLift.{u, v} _ _) (s, t)) = _
  rw [cgLift_μ_value]
  rfl

private def liftObjEnrichment (C : TopologicalCategory.{u, v}) : TopologicalCategory.{u,max u v} :=
  { Obj := ULift.{u} C
    enrichment :=
      { Hom x y := x.down ⟶[CompactlyGeneratedWeakHausdorff.{u}] y.down
        id x := eId CompactlyGeneratedWeakHausdorff.{u} x.down
        comp x y z := eComp CompactlyGeneratedWeakHausdorff.{u} x.down y.down z.down
        id_comp x y := e_id_comp CompactlyGeneratedWeakHausdorff.{u} x.down y.down
        comp_id x y := e_comp_id CompactlyGeneratedWeakHausdorff.{u} x.down y.down
        assoc a b c d := e_assoc CompactlyGeneratedWeakHausdorff.{u} a.down b.down c.down d.down } }

private def liftObjSingularUp (C : TopologicalCategory.{u, v}) :
    EnrichedFunctor SSet.{u} (singularEnrichment C) (singularEnrichment (liftObjEnrichment C)) where
  obj x := ULift.up x
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [tensorHom_id, Category.comp_id]
    rfl

private def liftObjSingularDown (C : TopologicalCategory.{u, v}) :
    EnrichedFunctor SSet.{u} (singularEnrichment (liftObjEnrichment C)) (singularEnrichment C) where
  obj x := x.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [tensorHom_id, Category.comp_id]
    rfl

private def liftObjNerveIso (C : TopologicalCategory.{u, v}) :
    topologicalNerve (liftObjEnrichment C) ≅ topologicalNerve C :=
  NatIso.ofComponents (fun q =>
    (show EnrichedFunctor SSet.{u} _ _ ≃ EnrichedFunctor SSet.{u} _ _ from
      { toFun := fun F => F.comp SSet.{u} (liftObjSingularDown C)
        invFun := fun F => F.comp SSet.{u} (liftObjSingularUp C)
        left_inv F := EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => by
          simp [EnrichedFunctor.comp, liftObjSingularUp, liftObjSingularDown]
        right_inv F := EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => by
          simp [EnrichedFunctor.comp, liftObjSingularUp, liftObjSingularDown] }).toIso)
    (by intros; rfl)

open CategoryTheory.Functor.LaxMonoidal

private abbrev singularLifted (C : TopologicalCategory.{u,max u v}) :=
  simplicialEnrichmentULift.{u, v} (ForgetEnrichment SSet.{u} (singularEnrichment C))

private abbrev liftSingular (C : TopologicalCategory.{u,max u v}) : SmallSimplicialCategory.{max u v} :=
  EnrichedCat.of SSet.{max u v} (singularEnrichment (liftHomEnrichment.{u, v, max u v} C))

private def liftedSingularComparison (C : TopologicalCategory.{u,max u v}) :
    singularLifted.{u, v} C ⟶ liftSingular.{u, v} C where
  obj x := x
  map x y := cgSingularLiftIso.{u, v}.hom.app
    ((show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y))
  map_id x := by
    let U := SSet.uliftFunctor.{v, u}
    let S₀ := cgSingular.{u}
    let S₁ := cgSingular.{max u v}
    let L₀ := cgLift.{u, v}
    let e := cgSingularLiftIso.{u, v}.hom
    let j := eId CompactlyGeneratedWeakHausdorff.{u} (show C from x)
    change (ε U ≫ U.map (ε S₀ ≫ S₀.map j)) ≫ e.app _ =
      ε S₁ ≫ S₁.map (ε L₀ ≫ L₀.map j)
    rw [Functor.map_comp, ← Category.assoc (ε U), ← comp_ε, Category.assoc]
    change ε (S₀ ⋙ U) ≫ (S₀ ⋙ U).map j ≫ e.app _ = _
    rw [e.naturality j, ← Category.assoc, NatTrans.IsMonoidal.unit (τ := e),
      comp_ε, Category.assoc, Functor.map_comp]
    rfl
  map_comp x y z := by
    let U := SSet.uliftFunctor.{v, u}
    let S₀ := cgSingular.{u}
    let S₁ := cgSingular.{max u v}
    let L₀ := cgLift.{u, v}
    let e := cgSingularLiftIso.{u, v}.hom
    let a := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y)
    let b := (show C from y) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from z)
    let k := eComp CompactlyGeneratedWeakHausdorff.{u} (show C from x) (show C from y) (show C from z)
    change (μ U _ _ ≫ U.map (μ S₀ a b ≫ S₀.map k)) ≫ e.app _ =
      (e.app a ⊗ₘ e.app b) ≫ μ S₁ _ _ ≫ S₁.map (μ L₀ a b ≫ L₀.map k)
    rw [Functor.map_comp, ← Category.assoc (μ U _ _), ← comp_μ, Category.assoc]
    change μ (S₀ ⋙ U) a b ≫ (S₀ ⋙ U).map k ≫ e.app _ = _
    rw [e.naturality k, ← Category.assoc, NatTrans.IsMonoidal.tensor (τ := e), comp_μ,
      Category.assoc, Category.assoc, Functor.map_comp]
    rfl

private def liftedSingularComparisonInv (C : TopologicalCategory.{u,max u v}) :
    liftSingular.{u, v} C ⟶ singularLifted.{u, v} C where
  obj x := x
  map x y := cgSingularLiftIso.{u, v}.inv.app
    ((show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y))
  map_id x := by
    let a := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from x)
    let e := cgSingularLiftIso.{u, v}.app a
    apply (cancel_mono e.hom).mp
    change (eId SSet.{max u v} (C := liftSingular C) x ≫ e.inv) ≫ e.hom =
      eId SSet.{max u v} (C := singularLifted C) x ≫ e.hom
    rw [Category.assoc, e.inv_hom_id]
    exact (Category.comp_id _).trans ((liftedSingularComparison C).map_id x).symm
  map_comp x y z := by
    let a := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from y)
    let b := (show C from y) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from z)
    let c := (show C from x) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from z)
    let e := cgSingularLiftIso.{u, v}
    let F := liftedSingularComparison.{u, v} C
    apply (cancel_mono (e.app c).hom).mp
    change (eComp SSet.{max u v} (C := liftSingular C) x y z ≫ (e.app c).inv) ≫ (e.app c).hom =
      (((e.app a).inv ⊗ₘ (e.app b).inv) ≫ eComp SSet.{max u v} (C := singularLifted C) x y z) ≫ (e.app c).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      show eComp SSet.{max u v} (C := singularLifted C) x y z ≫ (e.app c).hom =
        ((e.app a).hom ⊗ₘ (e.app b).hom) ≫ eComp SSet.{max u v} (C := liftSingular C) x y z from
          F.map_comp x y z,
      ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
      tensorHom_id]
    exact (Category.id_comp _).symm

private def liftedSingularIso (C : TopologicalCategory.{u,max u v}) :
    singularLifted.{u, v} C ≅ liftSingular.{u, v} C where
  hom := liftedSingularComparison C
  inv := liftedSingularComparisonInv C
  hom_inv_id := EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => by
    rw [eqToHom_refl, Category.comp_id]
    exact cgSingularLiftIso.hom_inv_id_app _)
  inv_hom_id := EnrichedFunctor.ext _ (fun _ => rfl) (fun x y => by
    rw [eqToHom_refl, Category.comp_id]
    exact cgSingularLiftIso.inv_hom_id_app _)

private def liftNerveIso (C : TopologicalCategory.{u, v}) :
    topologicalNerve (liftHomEnrichment.{u, v, max u v} (liftObjEnrichment C)) ≅ topologicalNerve C :=
  let A := liftObjEnrichment C
  (simplicialNerveFunctor.mapIso (liftedSingularIso.{u, v} A)).symm ≪≫
    simplicialNerveEnrichmentULiftIso.{u, v} (ForgetEnrichment SSet.{u} (singularEnrichment A)) ≪≫
    liftObjNerveIso C

private theorem liftObj_isFiltered_iff (C : TopologicalCategory.{u, v}) :
    (liftObjEnrichment C).IsFiltered ↔ C.IsFiltered := by
  constructor
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n (fun i => ULift.up (a i))
      exact ⟨z.down, hz⟩
    · obtain ⟨z, g, b, hf⟩ := h.2 (ULift.up x) (ULift.up y) n f
      exact ⟨z.down, g, b, hf⟩
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n (fun i => (a i).down)
      exact ⟨ULift.up z, hz⟩
    · obtain ⟨z, g, b, hf⟩ := h.2 x.down y.down n f
      exact ⟨ULift.up z, g, b, hf⟩

private theorem liftHom_isFiltered_iff (C : TopologicalCategory.{u,w}) :
    (liftHomEnrichment.{u, v, w} C).IsFiltered ↔ C.IsFiltered := by
  constructor
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n a
      exact ⟨z, fun i => (hz i).map ULift.down⟩
    · let up := ContinuousMap.ofClass (Homeomorph.ulift.symm :
        homSpace (C := C) x y ≃ₜ homSpace (C := liftHomEnrichment.{u, v, w} C) x y)
      obtain ⟨z, g, b, hf⟩ := h.2 x y n (up.comp f)
      let down := ContinuousMap.ofClass (Homeomorph.ulift :
        homSpace (C := liftHomEnrichment.{u, v, w} C) x z ≃ₜ homSpace (C := C) x z)
      refine ⟨z, g.down, b.down, ?_⟩
      have he : down.comp ((postcomposeHomSpace (C := liftHomEnrichment.{u, v, w} C) x g).comp (up.comp f)) =
          (postcomposeHomSpace x g.down).comp f := by
        ext t
        change (composePoints (C := liftHomEnrichment.{u, v, w} C) (ULift.up (f t)) g).down =
          composePoints (f t) g.down
        rw [lift_composePoints]
      rw [← he]
      exact (ContinuousMap.Homotopic.refl down).comp hf
  · intro h
    refine ⟨fun n a => ?_, fun x y n f => ?_⟩
    · obtain ⟨z, hz⟩ := h.1 n a
      exact ⟨z, fun i => (hz i).map ULift.up⟩
    · let down := ContinuousMap.ofClass (Homeomorph.ulift :
        homSpace (C := liftHomEnrichment.{u, v, w} C) x y ≃ₜ homSpace (C := C) x y)
      obtain ⟨z, g, b, hf⟩ := h.2 x y n (down.comp f)
      let up := ContinuousMap.ofClass (Homeomorph.ulift.symm :
        homSpace (C := C) x z ≃ₜ homSpace (C := liftHomEnrichment.{u, v, w} C) x z)
      refine ⟨z, ULift.up g, ULift.up b, ?_⟩
      have he : up.comp ((postcomposeHomSpace (C := C) x g).comp (down.comp f)) =
          (postcomposeHomSpace (C := liftHomEnrichment.{u, v, w} C) x (ULift.up g)).comp f := by
        apply ContinuousMap.ext
        intro t
        exact (lift_composePoints C (f t) (ULift.up g)).symm
      rw [← he]
      exact (ContinuousMap.Homotopic.refl up).comp hf

private theorem isFiltered_iff_topologicalNerve_sameUniverse {C : TopologicalCategory.{u, u}} :
    C.IsFiltered ↔ HigherToposTheory.IsFiltered (topologicalNerve C) :=
  ⟨IsFiltered.topologicalNerve_sameUniverse, isFiltered_of_topologicalNerve⟩

/-- HTT Proposition 5.3.1.15 with independent object and mapping-space universes. -/
theorem isFiltered_iff_topologicalNerve {C : TopologicalCategory.{u, v}} :
    C.IsFiltered ↔ HigherToposTheory.IsFiltered (topologicalNerve C) := by
  let D := liftHomEnrichment.{u, v, max u v} (liftObjEnrichment C)
  exact (liftObj_isFiltered_iff C).symm.trans <|
    (liftHom_isFiltered_iff (liftObjEnrichment C)).symm.trans <|
      (isFiltered_iff_topologicalNerve_sameUniverse (C := D)).trans <|
        isKappaFiltered_iff_of_iso (liftNerveIso C) Cardinal.aleph0

/-- A filtered topological category has a filtered coherent nerve. -/
theorem IsFiltered.topologicalNerve {C : TopologicalCategory.{u, v}} (h : C.IsFiltered) :
    HigherToposTheory.IsFiltered (HigherToposTheory.topologicalNerve C) :=
  isFiltered_iff_topologicalNerve.mp h

end

end HigherToposTheory.TopologicalCategory
