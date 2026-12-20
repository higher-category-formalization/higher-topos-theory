module

public import HigherToposTheory.Chapter4.FiniteNonsingularCofinalPoset
public import HigherToposTheory.Chapter4.FiniteNonsingularGraphAttachment
import all HigherToposTheory.Chapter4.FiniteNonsingularGraphAttachment
import all HigherToposTheory.Chapter2.SimplicialSliceBaseChange
import all HigherToposTheory.Chapter2.ProductSimplexTests
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter1.SimplicialJoinDegreewise
import all HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct

/-!
# Finite cofinal desingularization

For [HTT Variant 4.2.3.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=274),
we use the pullback-and-cone construction of
[Kerodon Proposition 6.3.6.14](https://kerodon.net/tag/02MQ) and
[Remark 6.3.6.16](https://kerodon.net/tag/02MT). The comparison maps in
this proof are right cofinal after arbitrary base change. The construction
uses the pullback of the attaching map, so it can proceed without a chosen
lift of that map to the nonsingular model.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- A map all of whose pullbacks are cofinal. -/
def IsUniversallyCofinal {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ ⦃Z P : SSet.{u}⦄ ⦃t : P ⟶ X⦄ ⦃l : P ⟶ Z⦄ ⦃b : Z ⟶ Y⦄,
    IsPullback t l f b → IsCofinal l

theorem IsUniversallyCofinal.isCofinal {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsUniversallyCofinal f) : IsCofinal f :=
  hf (IsPullback.of_id_fst (f := f))

/-- Every isomorphism is universally cofinal. -/
theorem isUniversallyCofinal_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsUniversallyCofinal f := by
  intro Z P t l b h
  let := h.isIso_snd_of_isIso
  exact isCofinal_of_isIso l

theorem IsUniversallyCofinal.comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsUniversallyCofinal f) (hg : IsUniversallyCofinal g) :
    IsUniversallyCofinal (f ≫ g) := by
  intro T P t l b h
  let s := pullback.lift (t ≫ f) l (by simpa only [Category.assoc] using h.w)
  have hs : IsPullback t s f (pullback.fst g b) := by
    apply IsPullback.of_bot (t := IsPullback.of_hasPullback g b)
    · simpa only [s, pullback.lift_snd] using h
    · exact (pullback.lift_fst _ _ _).symm
  simpa only [s, pullback.lift_snd] using (hf hs).comp (hg (IsPullback.of_hasPullback g b))

theorem IsUniversallyCofinal.of_isPullback {X Y Z P : SSet.{u}} {f : X ⟶ Y}
    {t : P ⟶ X} {l : P ⟶ Z} {b : Z ⟶ Y} (hf : IsUniversallyCofinal f)
    (sq : IsPullback t l f b) : IsUniversallyCofinal l := by
  intro W Q t' l' b' sq'
  exact hf (sq'.paste_horiz sq)

private theorem cofinal_fst_cone (X W : SSet.{u}) :
    IsCofinal (fst X (simplicialRightCone W)) := by
  have h := (isRightAnodyne_simplicialRightConePoint W).whiskerLeft X
  apply (isCofinal_comp_iff (isCofinal_of_isRightAnodyne h) _).1
  rw [whiskerLeft_fst]
  change IsCofinal (fst X (Δ[0] : SSet.{u}))
  have : IsIso (fst X (Δ[0] : SSet.{u})) :=
    (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ _).1
      ⟨tensorProductIsBinaryProduct X (Δ[0] : SSet.{u})⟩
  exact isCofinal_of_isIso _

private theorem universallyCofinal_fst_cone (X W : SSet.{u}) :
    IsUniversallyCofinal (fst X (simplicialRightCone W)) := by
  intro Z P t l b sq
  let sq' := (isPullback_whiskerRight_fst (T := simplicialRightCone W) b)
  let e := sq.isoIsPullback _ _ sq'
  rw [← sq.isoIsPullback_hom_snd _ _ sq']
  exact (isCofinal_of_isIso e.hom).comp (cofinal_fst_cone Z W)

private theorem cofinal_pullback_map_of_pushouts {Q Z : SSet.{u}} (z : Z ⟶ Q)
    {A B C D A' B' C' D' : Over Q}
    {a : A ⟶ C} {i : A ⟶ B} {j : C ⟶ D} {b : B ⟶ D} [Mono i.left]
    {a' : A' ⟶ C'} {i' : A' ⟶ B'} {j' : C' ⟶ D'} {b' : B' ⟶ D'} [Mono i'.left]
    (h : IsPushout a.left i.left j.left b.left)
    (h' : IsPushout a'.left i'.left j'.left b'.left)
    {αA : A' ⟶ A} {αB : B' ⟶ B} {αC : C' ⟶ C} (φ : D' ⟶ D)
    (ha : a' ≫ αC = αA ≫ a) (hi : i' ≫ αB = αA ≫ i)
    (hj : j' ≫ φ = αC ≫ j) (hb : b' ≫ φ = αB ≫ b)
    (hA : IsUniversallyCofinal αA.left) (hB : IsUniversallyCofinal αB.left)
    (hC : IsUniversallyCofinal αC.left) : IsCofinal ((Over.pullback z).map φ).left := by
  let F := Over.pullback z
  have M : ∀ {P R : Over Q} (f : P ⟶ R) [Mono f.left], Mono (F.map f).left :=
    fun f ↦ (SimplicialSliceBaseChange.baseChangeMap_pullback z f).mono_fst_of_mono
  have := M i
  have := M i'
  apply (isCofinal_iff_isRightCofinal _).2
  refine isRightCofinal_of_isPushout
    (SimplicialSliceBaseChange.isPushout_pullback_map_of_mono z h.flip).flip
    (SimplicialSliceBaseChange.isPushout_pullback_map_of_mono z h'.flip).flip
    (αA := (F.map αA).left) (αB := (F.map αB).left) (αT := (F.map αC).left)
    ((F.map φ).left) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [Functor.map_comp, Over.comp_left] using congrArg (fun f ↦ (F.map f).left) ha
  · simpa only [Functor.map_comp, Over.comp_left] using congrArg (fun f ↦ (F.map f).left) hi
  · simpa only [Functor.map_comp, Over.comp_left] using congrArg (fun f ↦ (F.map f).left) hj
  · simpa only [Functor.map_comp, Over.comp_left] using congrArg (fun f ↦ (F.map f).left) hb
  · exact (isCofinal_iff_isRightCofinal _).1
      (hA (SimplicialSliceBaseChange.baseChangeMap_pullback z αA).flip)
  · exact (isCofinal_iff_isRightCofinal _).1
      (hB (SimplicialSliceBaseChange.baseChangeMap_pullback z αB).flip)
  · exact (isCofinal_iff_isRightCofinal _).1
      (hC (SimplicialSliceBaseChange.baseChangeMap_pullback z αC).flip)

private theorem universallyCofinal_of_pushouts
    {A B C D A' B' C' D' : SSet.{u}}
    {a : A ⟶ C} {i : A ⟶ B} {j : C ⟶ D} {b : B ⟶ D} [Mono i]
    {a' : A' ⟶ C'} {i' : A' ⟶ B'} {j' : C' ⟶ D'} {b' : B' ⟶ D'} [Mono i']
    (h : IsPushout a i j b) (h' : IsPushout a' i' j' b')
    {αA : A' ⟶ A} {αB : B' ⟶ B} {αC : C' ⟶ C} (φ : D' ⟶ D)
    (ha : a' ≫ αC = αA ≫ a) (hi : i' ≫ αB = αA ≫ i)
    (hj : j' ≫ φ = αC ≫ j) (hb : b' ≫ φ = αB ≫ b)
    (hA : IsUniversallyCofinal αA) (hB : IsUniversallyCofinal αB)
    (hC : IsUniversallyCofinal αC) : IsUniversallyCofinal φ := by
  intro Z P t l z sq
  let oa : Over.mk (a ≫ j) ⟶ Over.mk j := Over.homMk a rfl
  let oi : Over.mk (a ≫ j) ⟶ Over.mk b := Over.homMk i h.w.symm
  let oj : Over.mk j ⟶ Over.mk (𝟙 D) := Over.homMk j (Category.comp_id _)
  let ob : Over.mk b ⟶ Over.mk (𝟙 D) := Over.homMk b (Category.comp_id _)
  let oa' : Over.mk (a' ≫ j' ≫ φ) ⟶ Over.mk (j' ≫ φ) := Over.homMk a' rfl
  let oi' : Over.mk (a' ≫ j' ≫ φ) ⟶ Over.mk (b' ≫ φ) := Over.homMk i'
    (by change i' ≫ b' ≫ φ = a' ≫ j' ≫ φ; rw [← Category.assoc, ← Category.assoc, h'.w])
  let oj' : Over.mk (j' ≫ φ) ⟶ Over.mk φ := Over.homMk j' rfl
  let ob' : Over.mk (b' ≫ φ) ⟶ Over.mk φ := Over.homMk b' rfl
  let oαA : Over.mk (a' ≫ j' ≫ φ) ⟶ Over.mk (a ≫ j) := Over.homMk αA
    (by change αA ≫ a ≫ j = a' ≫ j' ≫ φ; rw [hj, ← Category.assoc a', ha, Category.assoc])
  let oαB : Over.mk (b' ≫ φ) ⟶ Over.mk b := Over.homMk αB hb.symm
  let oαC : Over.mk (j' ≫ φ) ⟶ Over.mk j := Over.homMk αC hj.symm
  let oφ : Over.mk φ ⟶ Over.mk (𝟙 D) := Over.homMk φ (Category.comp_id _)
  let F := Over.pullback z
  have : Mono oi.left := inferInstanceAs (Mono i)
  have : Mono oi'.left := inferInstanceAs (Mono i')
  have hc := cofinal_pullback_map_of_pushouts z
    (a := oa) (i := oi) (j := oj) (b := ob) (a' := oa') (i' := oi') (j' := oj') (b' := ob')
    h h' (αA := oαA) (αB := oαB) (αC := oαC) oφ
    (Over.OverMorphism.ext ha) (Over.OverMorphism.ext hi)
    (Over.OverMorphism.ext hj) (Over.OverMorphism.ext hb) hA hB hC
  let ρ := pullback.snd (𝟙 D) z
  let : IsIso ρ := (IsPullback.of_hasPullback (𝟙 D) z).isIso_snd_of_isIso
  have hr : (F.map oφ).left ≫ ρ = pullback.snd φ z := by
    exact pullback.lift_snd _ _ _
  have hd : IsCofinal (pullback.snd φ z) := hr ▸ hc.comp (isCofinal_of_isIso ρ)
  rw [← sq.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback φ z)]
  exact (isCofinal_of_isIso _).comp hd

private theorem finite_rightCone (X : SSet.{u}) [X.Finite] : (simplicialRightCone X).Finite where
  finite := Finite.of_injective _
    (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding X (Δ[0] : SSet.{u})).injective

private theorem mono_of_mem_simplex_range {X Y : SSet.{u}} [X.Nonsingular]
    (f : X ⟶ Y) [Mono f] {n : ℕ} (x : Y.nonDegenerate n)
    (hx : x.val ∈ Set.range (f.app (op ⦋n⦌))) : Mono (yonedaEquiv.symm x.val) := by
  obtain ⟨z, hz⟩ := hx
  have hz' : z ∈ X.nonDegenerate n := (nonDegenerate_iff_of_mono f z).1 (hz ▸ x.property)
  let := Nonsingular.mono' z hz'
  rw [← hz, ← yonedaEquiv_symm_comp]
  infer_instance

private theorem augmented_simplex_has_monic_cone_cover (X : SSet.{u}) [X.Nonsingular]
    (d : AugmentedSimplexCategory) (z : (terminalAugmentation.obj X).obj (op d)) :
    ∃ (Y : SSet.{u}) (f : Y ⟶ X), Mono f ∧ (simplicialRightCone Y).Nonsingular ∧
      z ∈ Set.range ((terminalAugmentation.map f).app (op d)) := by
  cases d with
  | star =>
    let E := ⊥_ SSet.{u}
    let f : E ⟶ X := initial.to X
    refine ⟨E, f, inferInstanceAs (Mono (initial.to X)), ?_, ?_⟩
    · exact Nonsingular.of_iso (simplicialJoinLeftUnitIso
        (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u}))
    · exact terminalAugmentation_mem_range_of_eq_star f rfl z
  | of q =>
    obtain ⟨m⟩ := q
    let y : X _⦋m⦌ := cast (terminalAugmentation_obj_of X ⦋m⦌) z
    obtain ⟨s, g, _, w, hw⟩ := X.exists_nonDegenerate y
    let f : (Δ[s] : SSet.{u}) ⟶ X := yonedaEquiv.symm w.val
    refine ⟨Δ[s], f, Nonsingular.mono w, Nonsingular.of_iso (simplicialJoinStdIso s 0).symm, ?_⟩
    apply (terminalAugmentation_mem_range_of f ⦋m⦌ z).2
    refine ⟨stdSimplex.objEquiv.symm g, ?_⟩
    rw [show f = SSet.yonedaEquiv.symm w.val from rfl, SSet.yonedaEquiv_symm_app, Equiv.apply_symm_apply]
    exact hw.symm

private theorem nonsingular_rightCone (X : SSet.{u}) [X.Nonsingular] :
    (simplicialRightCone X).Nonsingular where
  mono {n} x := by
    obtain ⟨⟨k, z⟩, hz⟩ :=
      (simplicialJoinDegreeEquiv X (Δ[0] : SSet.{u}) (op ⦋n⦌)).surjective x.val
    let d := (augmentedOrdinalCutBlocks (WithInitial.of ⦋n⦌) k).1
    let e := (augmentedOrdinalCutBlocks (WithInitial.of ⦋n⦌) k).2
    obtain ⟨Y, f, hf, hY, h⟩ := augmented_simplex_has_monic_cone_cover X d z.1
    let j := simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
    let : (simplicialJoin Y (Δ[0] : SSet.{u})).Nonsingular := hY
    let : Mono j := simplicialJoin_map_mono _ _
    have hid : z.2 ∈ Set.range ((terminalAugmentation.map (𝟙 (Δ[0] : SSet.{u}))).app (op e)) :=
      terminalAugmentation_mem_range_id _ _ _
    apply mono_of_mem_simplex_range j x
    rw [← hz]
    exact (simplicialJoin_map_mem_range_iff f (𝟙 _) (op ⦋n⦌) k z).2 ⟨h, hid⟩

private instance mono_rightConeDiagram (W : SSet.{u}) : Mono (simplicialRightConeDiagram.app W) :=
  LeanFormalizations.Quasicategories.mono_inl _ _

private theorem mono_pullback_into_tensor {A K L : SSet.{u}} (p : L ⟶ K) (a : A ⟶ K) :
    Mono (lift (pullback.fst p a) (pullback.snd p a)) := by
  constructor
  intro Z f g h
  apply pullback.hom_ext
  · simpa only [Category.assoc, lift_fst] using congrArg (· ≫ fst L A) h
  · simpa only [Category.assoc, lift_snd] using congrArg (· ≫ snd L A) h

namespace CofinalAttachment

variable {A B K L : SSet.{u}} (a : A ⟶ K) (i : A ⟶ B) (p : L ⟶ K)

/-- The pullback parametrizing all lifts to the old nonsingular model. -/
abbrev Boundary := pullback p a

/-- The graph on the old side, in its product with the cone of the pullback. -/
def oldGraph : Boundary a p ⟶ L ⊗ simplicialRightCone (Boundary a p) :=
  lift (pullback.fst p a) (simplicialRightConeDiagram.app _)

/-- The graph on the new side, in its product with the same cone. -/
def newGraph : Boundary a p ⟶ B ⊗ simplicialRightCone (Boundary a p) :=
  lift (pullback.snd p a ≫ i) (simplicialRightConeDiagram.app _)

instance mono_oldGraph : Mono (oldGraph a p) := by
  exact mono_of_mono_fac (lift_snd (pullback.fst p a) (simplicialRightConeDiagram.app _))

instance mono_newGraph : Mono (newGraph a i p) := by
  exact mono_of_mono_fac (lift_snd (pullback.snd p a ≫ i) (simplicialRightConeDiagram.app _))

/-- The attachment along the two graphs of the pullback of the boundary. -/
abbrev Model := pushout (oldGraph a p) (newGraph a i p)

instance finite_model [A.Finite] [B.Finite] [L.Finite] : (Model a i p).Finite := by
  let : (simplicialRightCone (Boundary a p)).Finite := finite_rightCone _
  exact finite_of_epi (coprod.desc (pushout.inl _ _) (pushout.inr _ _))

instance nonsingular_model [B.Nonsingular] [L.Nonsingular] [Mono i] : (Model a i p).Nonsingular := by
  let : A.Nonsingular := Nonsingular.of_mono i
  let : (L ⊗ A).Nonsingular := nonsingular_tensor _ _
  let := mono_pullback_into_tensor p a
  let : (Boundary a p).Nonsingular := Nonsingular.of_mono (lift (pullback.fst p a) (pullback.snd p a))
  let : (simplicialRightCone (Boundary a p)).Nonsingular := nonsingular_rightCone _
  let : (L ⊗ simplicialRightCone (Boundary a p)).Nonsingular := nonsingular_tensor _ _
  let : (B ⊗ simplicialRightCone (Boundary a p)).Nonsingular := nonsingular_tensor _ _
  exact nonsingular_pushout (oldGraph a p) (newGraph a i p)

/-- The actual comparison from the attachment of the models to the original attachment. -/
def comparison : Model a i p ⟶ pushout a i :=
  pushout.desc (fst _ _ ≫ p ≫ pushout.inl a i) (fst _ _ ≫ pushout.inr a i) (by
    simp only [oldGraph, newGraph, lift_fst_assoc, Category.assoc]
    rw [← Category.assoc (pullback.fst p a) p, pullback.condition,
      Category.assoc, pushout.condition])

/-- On the old model, the comparison forgets the cone coordinate. -/
@[reassoc (attr := simp)]
theorem comparison_inl : pushout.inl (oldGraph a p) (newGraph a i p) ≫ comparison a i p =
    fst _ _ ≫ p ≫ pushout.inl a i :=
  pushout.inl_desc _ _ _

/-- On the new cell, the comparison forgets the cone coordinate. -/
@[reassoc (attr := simp)]
theorem comparison_inr : pushout.inr (oldGraph a p) (newGraph a i p) ≫ comparison a i p =
    fst _ _ ≫ pushout.inr a i :=
  pushout.inr_desc _ _ _

/-- The new model remains cofinal under every base change of the attachment. -/
theorem universallyCofinal_comparison [Mono i] (hp : IsUniversallyCofinal p) :
    IsUniversallyCofinal (comparison a i p) := by
  refine universallyCofinal_of_pushouts (IsPushout.of_hasPushout a i)
    (IsPushout.of_hasPushout (oldGraph a p) (newGraph a i p))
    (αA := pullback.snd p a) (αB := fst _ _) (αC := fst _ _ ≫ p)
    (comparison a i p) ?_ ?_ ?_ ?_ (hp.of_isPullback (IsPullback.of_hasPullback p a))
    (universallyCofinal_fst_cone B _) ((universallyCofinal_fst_cone L _).comp hp)
  · rw [← Category.assoc, oldGraph, lift_fst, pullback.condition]
  · exact lift_fst _ _
  · rw [comparison, pushout.inl_desc, Category.assoc]
  · exact pushout.inr_desc _ _ _

end CofinalAttachment

private theorem nonsingular_sigma {J : Type u} (F : J → SSet.{u})
    [∀ j, (F j).Nonsingular] : (∐ F).Nonsingular where
  mono {n} x := by
    obtain ⟨⟨j⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) (coproductIsCoproduct F)) x.val
    exact mono_of_mem_simplex_range (Sigma.ι F j) x ⟨y, hy⟩

private abbrev emptySkeletonInclusion (K : SSet.{u}) : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
private theorem finite_nonsingular_skeleton_model (K : SSet.{u}) [K.Finite] (n : ℕ) :
    ∃ L : SSet.{u}, L.Finite ∧ L.Nonsingular ∧
      ∃ p : L ⟶ (skeletonOfMono (emptySkeletonInclusion K) n : SSet.{u}), IsUniversallyCofinal p := by
  let k := emptySkeletonInclusion K
  change ∃ L : SSet.{u}, L.Finite ∧ L.Nonsingular ∧
    ∃ p : L ⟶ (skeletonOfMono k n : SSet.{u}), IsUniversallyCofinal p
  induction n with
  | zero =>
    have hb : skeletonOfMono k 0 = ⊥ := (skeletonOfMono_zero k).trans (Subfunctor.range_ι _)
    let e := Subcomplex.eqToIso hb.symm
    refine ⟨((⊥ : K.Subcomplex) : SSet.{u}), inferInstance, ⟨?_⟩, e.hom,
      isUniversallyCofinal_of_isIso _⟩
    rintro d ⟨⟨x, hx⟩, _⟩
    simp at hx
  | succ n ih =>
    obtain ⟨L, hf, hn, p, hp⟩ := ih
    let : L.Finite := hf
    let : L.Nonsingular := hn
    let : Finite (Cell k n) := Finite.of_injective (fun c : Cell k n ↦ c.simplex)
      (fun _ _ h ↦ Cell.ext h)
    let : (sigmaStdSimplex k n).Nonsingular :=
      nonsingular_sigma (fun _ : Cell k n ↦ (Δ[n] : SSet.{u}))
    let : Mono (l k n) := inferInstanceAs (Mono (Limits.Sigma.map _))
    let a := t k n
    let i := l k n
    let f := CofinalAttachment.comparison a i p
    let sq := isPushout k n
    exact ⟨CofinalAttachment.Model a i p, inferInstance, inferInstance,
      f ≫ sq.isoPushout.inv, (CofinalAttachment.universallyCofinal_comparison a i p hp).comp
        (isUniversallyCofinal_of_isIso _)⟩

/-- Every finite simplicial set admits a finite nonsingular model whose comparison is
cofinal after every base change. -/
theorem exists_finite_nonsingular_universallyCofinal (K : SSet.{u}) [K.Finite] :
    ∃ L : SSet.{u}, L.Finite ∧ L.Nonsingular ∧ ∃ p : L ⟶ K, IsUniversallyCofinal p := by
  obtain ⟨n, _⟩ := hasDimensionLT_of_finite K
  have htop : skeletonOfMono (emptySkeletonInclusion K) n = ⊤ := by
    apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
    intro d hd x _
    rw [skeletonOfMono_obj_eq_top _ hd]
    exact Set.mem_univ x
  obtain ⟨L, hf, hn, p, hp⟩ := finite_nonsingular_skeleton_model K n
  let e := Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso K
  exact ⟨L, hf, hn, p ≫ e.hom, hp.comp (isUniversallyCofinal_of_isIso _)⟩

/-- HTT Variant 4.2.3.16. The nerve of a finite poset maps cofinally to any
finite simplicial set, and this nerve is itself finite. -/
theorem exists_isCofinal_nerve_finite_poset (K : SSet.{u}) [K.Finite] :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P) (_ : (nerve P).Finite)
      (f : nerve P ⟶ K), IsCofinal f := by
  obtain ⟨L, hf, hn, p, hp⟩ := exists_finite_nonsingular_universallyCofinal K
  let : L.Finite := hf
  let : L.Nonsingular := hn
  obtain ⟨P, hP, hPf, hN, f, h⟩ := exists_isCofinal_nerve_finite_poset_of_nonsingular L
  exact ⟨P, hP, hPf, hN, f ≫ p, h.comp hp.isCofinal⟩

end
end HigherToposTheory
