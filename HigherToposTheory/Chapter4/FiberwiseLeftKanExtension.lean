module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.PointedMappingFibration
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# Left Kan extensions along full inclusions over a base

[HTT Lemma 4.3.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=307)
(April 2017, printed pp. 289–290). For a full inclusion over the base of two
coCartesian fibrations, preservation of coCartesian edges makes the strict
fiber comma inclusion right anodyne. Cofinal restriction compares the actual
pointwise colimit cones for both directions of the lemma.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan identityLeftExtension
  identityLeftExtension_isLeftKan_iff)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.FiberwiseLeftKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C E D : SSet.{u}}

abbrev inclusion (P : ObjectProperty C.HomotopyCategory) := (fullSubcategory C P).ι

/-- The projection of the restricted comma simplicial set to the base overcategory. -/
abbrev commaToBase (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (s : Δ[0] ⟶ C) {t : Δ[0] ⟶ E} (h : s ≫ p = t) :
    relativeLink (inclusion P) s ⟶ simplicialOvercategory t :=
  pullback.fst _ _ ≫ simplicialOvercategoryChange s (𝟙 _) p ((Category.id_comp _).trans h)

private theorem lift_slice_square (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (s : Δ[0] ⟶ C) {n : ℕ} (i : Fin (n + 3))
    {d : (Λ[n + 2, i] : SSet.{u}) ⟶ relativeLink (inclusion P) s}
    {b : Δ[n + 2] ⟶ simplicialOvercategory (s ≫ p)}
    (sq : CommSq d (horn (n + 2) i).ι (commaToBase P p s rfl) b)
    (ambient : CommSq (d ≫ pullback.fst _ _) (horn (n + 2) i).ι
      (simplicialOvercategoryPostcomp s p) b) (h : ambient.HasLift) : sq.HasLift := by
  let := h
  let l := ambient.lift
  let a := l ≫ simplicialOvercategoryProjection s
  have ha : Subcomplex.range a ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let w : (Λ[n + 2, i] : SSet.{u}) _⦋0⦌ := ⟨v, by
      rw [horn_obj_eq_univ i 0 (by omega)]
      trivial⟩
    have hw : (horn (n + 2) i).ι.app (op ⦋0⦌) w = v := rfl
    have h₀ : (horn (n + 2) i).ι ≫ a = d ≫ linkProjection _ s ≫ inclusion P := by
      rw [← Category.assoc, ambient.fac_left, Category.assoc, pullback.condition]
    have h₁ := ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) w
    change a.app (op ⦋0⦌) ((horn (n + 2) i).ι.app (op ⦋0⦌) w) =
      ((d ≫ linkProjection _ s).app (op ⦋0⦌) w).val at h₁
    rw [hw] at h₁
    rw [h₁]
    exact (mem_fullSubcategory_obj_zero P _).1 ((d ≫ linkProjection _ s).app _ w).property
  let k : (Δ[n + 2] : SSet.{u}) ⟶ relativeLink (inclusion P) s :=
    pullback.lift l (Subcomplex.lift a ha) (Subcomplex.lift_ι _ _).symm
  refine CommSq.HasLift.mk' ⟨k, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ambient.fac_left]
    · apply (cancel_mono (inclusion P)).1
      rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Subcomplex.lift_ι,
        ← Category.assoc, ambient.fac_left, Category.assoc, pullback.condition]
      rfl
  · change k ≫ pullback.fst _ _ ≫ simplicialOvercategoryPostcomp s p = b
    rw [pullback.lift_fst_assoc, ambient.fac_right]

private theorem restrictedEdge (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (s : Δ[0] ⟶ C) {e : Δ[1] ⟶ relativeLink (inclusion P) s}
    (he : IsCocartesianEdge (simplicialOvercategoryPostcomp s p) (e ≫ pullback.fst _ _)) :
    IsCocartesianEdge (commaToBase P p s rfl) e := by
  rw [isCocartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn] at he ⊢
  intro n d b sq hedge
  let ambient : CommSq (d ≫ pullback.fst _ _) (horn (0 + n + 2) 0).ι
      (simplicialOvercategoryPostcomp s p) b := ⟨by simpa only [Category.assoc] using sq.w⟩
  exact lift_slice_square P p s 0 sq ambient
    (he n ambient (by rw [← Category.assoc, hedge]))

/-- The actual restricted slice projection is coCartesian. Its lifts come from
coCartesian lifts in the source followed by the slice lifting property. -/
theorem isCocartesianFibration_commaToBase (P : ObjectProperty C.HomotopyCategory)
    {p : C ⟶ E} {q : (fullSubcategory C P : SSet.{u}) ⟶ E} (w : inclusion P ≫ p = q)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hi : ∀ e, IsCocartesianEdge q e → IsCocartesianEdge p (e ≫ inclusion P))
    (s : Δ[0] ⟶ C) {t : Δ[0] ⟶ E} (h : s ≫ p = t) :
    IsCocartesianFibration (commaToBase P p s h) := by
  subst t
  have hs := hp.isCocartesianFibration_simplicialOvercategoryPostcomp s
  rw [isCocartesianFibration_iff_shared] at hs hq ⊢
  constructor
  · intro A B j hj
    obtain ⟨i, h₀, hn⟩ := hj
    refine ⟨fun {d b} sq ↦ ?_⟩
    let ambient : CommSq (d ≫ pullback.fst _ _) (horn _ i).ι
        (simplicialOvercategoryPostcomp s p) b := ⟨by simpa only [Category.assoc] using sq.w⟩
    exact lift_slice_square P p s i sq ambient
      ((hs.1 _ (.intro i h₀ hn)).sq_hasLift ambient)
  · intro x b hx
    obtain ⟨a, ha₀, hab, ha⟩ := hq.2 (x ≫ linkProjection _ s)
      (b ≫ simplicialOvercategoryProjection (s ≫ p)) (by
        rw [Category.assoc, ← w, ← pullback.condition_assoc, ← Category.assoc,
          ← simplicialOvercategoryPostcomp_projection, ← Category.assoc]
        change (x ≫ commaToBase P p s rfl) ≫ _ = _
        rw [hx, Category.assoc])
    have hEdge := hi a ((isCocartesianEdge_iff_shared _ _).2 ha)
    obtain ⟨f, hf₀, hfb, hfa⟩ := exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge
      s p (x ≫ pullback.fst _ _) b ((isCocartesianEdge_iff_shared _ _).1 hEdge)
      (by rw [← Category.assoc, ha₀, Category.assoc, Category.assoc,
        pullback.condition])
      (by rw [Category.assoc, w, hab]) (by simpa only [Category.assoc] using hx)
    let g : (Δ[1] : SSet.{u}) ⟶ relativeLink (inclusion P) s := pullback.lift f a hfa
    refine ⟨g, ?_, ?_, (isCocartesianEdge_iff_shared _ _).1 (restrictedEdge P p s ?_)⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hf₀]
      · rw [Category.assoc, pullback.lift_snd, ha₀]
    · change g ≫ pullback.fst _ _ ≫ simplicialOvercategoryPostcomp s p = b
      rw [pullback.lift_fst_assoc, hfb]
    · rw [pullback.lift_fst]
      exact (isCocartesianEdge_iff_shared _ _).2
        ((hp.isCocartesianEdge_simplicialOvercategoryPostcomp_iff s f).2
          ((isCocartesianEdge_iff_shared _ _).1 (hfa.symm ▸ hEdge)))

abbrev point {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x

/-- The strict fiber over the indicated vertex of the base. -/
abbrev Fiber (p : C ⟶ E) (y : E _⦋0⦌) := pullback p (point y)

/-- The inclusion of the strict fiber in the total simplicial set. -/
abbrev fiberIn (p : C ⟶ E) (y : E _⦋0⦌) : Fiber p y ⟶ C := pullback.fst _ _

/-- The full subcategory in the fiber spanned by the original selected vertices. -/
@[expose]
def fiberProperty (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E) (y : E _⦋0⦌) :
    ObjectProperty (Fiber p y).HomotopyCategory :=
  fun a ↦ P ((SSet.mapHomotopyCategory (fiberIn p y)).obj a)

/-- The map of the full subcategory in the fiber into the original full subcategory. -/
def fiberSourceIn (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E) (y : E _⦋0⦌) :
    (fullSubcategory (Fiber p y) (fiberProperty P p y) : SSet.{u}) ⟶
      (fullSubcategory C P : SSet.{u}) :=
  Subcomplex.lift (inclusion (fiberProperty P p y) ≫ fiberIn p y) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (mem_fullSubcategory_obj_zero (fiberProperty P p y) _).1 x.property)

@[reassoc]
theorem fiberSourceIn_inclusion (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (y : E _⦋0⦌) :
    fiberSourceIn P p y ≫ inclusion P = inclusion (fiberProperty P p y) ≫ fiberIn p y :=
  Subcomplex.lift_ι _ _

/-- The selected full subcategory in the fiber is the strict inverse image of the original one. -/
theorem fiberSource_isPullback (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (y : E _⦋0⦌) :
    IsPullback (inclusion (fiberProperty P p y)) (fiberSourceIn P p y) (fiberIn p y)
      (inclusion P) := by
  let lift : ∀ s : PullbackCone (fiberIn p y) (inclusion P), s.pt ⟶ (fullSubcategory (Fiber p y) (fiberProperty P p y) : SSet.{u}) := fun s ↦
    Subcomplex.lift s.fst (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      change P (HomotopyCategory.mk ((s.fst ≫ fiberIn p y).app (op ⦋0⦌) x))
      rw [s.condition]
      exact (mem_fullSubcategory_obj_zero P _).1 (s.snd.app _ x).property)
  refine IsPullback.of_isLimit
    (PullbackCone.IsLimit.mk (fiberSourceIn_inclusion P p y).symm lift
      (fun _ ↦ Subcomplex.lift_ι _ _) ?_ ?_)
  · intro s
    apply (cancel_mono (inclusion P)).1
    rw [Category.assoc, fiberSourceIn_inclusion, ← Category.assoc, Subcomplex.lift_ι, s.condition]
  · intro s m hm _
    exact (cancel_mono (inclusion (fiberProperty P p y))).1
      (hm.trans (Subcomplex.lift_ι _ _).symm)

/-- The same selected full subcategory, with its map to the original source, is the
strict fiber of the restricted projection. -/
theorem fiberSource_isStrictFiber (P : ObjectProperty C.HomotopyCategory)
    {p : C ⟶ E} {q : (fullSubcategory C P : SSet.{u}) ⟶ E} (w : inclusion P ≫ p = q)
    (y : E _⦋0⦌) :
    IsPullback (fiberSourceIn P p y)
      (inclusion (fiberProperty P p y) ≫ pullback.snd p (point y)) q (point y) := by
  rw [← w]
  exact (fiberSource_isPullback P p y).flip.paste_vert (IsPullback.of_hasPullback p (point y))

/-- The actual map of the fiberwise comma simplicial set to the total comma simplicial set. -/
def fiberCommaIn (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E) (y : E _⦋0⦌)
    (s : Δ[0] ⟶ Fiber p y) :
    relativeLink (inclusion (fiberProperty P p y)) s ⟶
      relativeLink (inclusion P) (s ≫ fiberIn p y) :=
  linkPostcomp (fiberSourceIn_inclusion P p y).symm rfl

@[reassoc]
theorem fiberCommaIn_projection (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (y : E _⦋0⦌) (s : Δ[0] ⟶ Fiber p y) :
    fiberCommaIn P p y s ≫ linkProjection (inclusion P) (s ≫ fiberIn p y) =
      linkProjection (inclusion (fiberProperty P p y)) s ≫ fiberSourceIn P p y :=
  linkPostcomp_projection _ _

/-- Evaluating the total cone along the comma inclusion is the fiber cone followed by
the inclusion of the strict fiber. -/
@[reassoc]
theorem fiberCommaIn_evaluation (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (y : E _⦋0⦌) (s : Δ[0] ⟶ Fiber p y) :
    simplicialJoinBifunctor.map (fiberCommaIn P p y s ×ₘ 𝟙 _) ≫
      linkEvaluation (inclusion P) (s ≫ fiberIn p y) =
      linkEvaluation (inclusion (fiberProperty P p y)) s ≫ fiberIn p y :=
  linkPostcomp_evaluation _ _

private theorem fiberIn_base (p : C ⟶ E) (y : E _⦋0⦌) :
    fiberIn p y ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ point y :=
  (pullback.condition (f := p) (g := point y)).trans
    (congrArg (· ≫ point y) (stdSimplex.isTerminalObj₀.hom_ext _ _))

theorem fiberPoint_base (p : C ⟶ E) (y : E _⦋0⦌) (s : Δ[0] ⟶ Fiber p y) :
    (s ≫ fiberIn p y) ≫ p = point y := by
  rw [Category.assoc, fiberIn_base, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (s ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
    Category.id_comp]

/-- The base projection of the total comma simplicial set at a vertex of the fiber. -/
abbrev fiberCommaToBase (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E) (y : E _⦋0⦌)
    (s : Δ[0] ⟶ Fiber p y) :
    relativeLink (inclusion P) (s ≫ fiberIn p y) ⟶ simplicialOvercategory (point y) :=
  commaToBase P p (s ≫ fiberIn p y) (fiberPoint_base p y s)

private theorem commaToBase_evaluation (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (s : Δ[0] ⟶ C) {t : Δ[0] ⟶ E} (h : s ≫ p = t) {U : SSet.{u}}
    (a : U ⟶ relativeLink (inclusion P) s) :
    (simplicialOvercategoryHomEquiv t U (a ≫ commaToBase P p s h)).val =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 _) ≫ linkEvaluation (inclusion P) s ≫ p := by
  subst t
  rw [show simplicialJoinBifunctor.map (a ×ₘ 𝟙 _) ≫ linkEvaluation (inclusion P) s ≫ p =
    (simplicialOvercategoryHomEquiv s U (a ≫ pullback.fst _ _)).val ≫ p from
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (linkEvaluation_on_probe _ _ a))]
  change (simplicialOvercategoryHomEquiv _ _ (a ≫ pullback.fst _ _ ≫
    simplicialOvercategoryPostcomp s p)).val = _
  rw [← Category.assoc, simplicialOvercategoryHomEquiv_postcomp]

private theorem identity_probe (y : E _⦋0⦌) {U : SSet.{u}} (b : U ⟶ Δ[0]) :
    (simplicialOvercategoryHomEquiv (point y) U (b ≫ actualPointOvercategoryIdentity y)).val =
      stdSimplex.isTerminalObj₀.from _ ≫ point y := by
  rw [simplicialOvercategoryHomEquiv_naturality, actualPointOvercategoryIdentity_evaluation,
    SSet.comp_const, SSet.comp_const]

private theorem joinMap_comp {U V W : SSet.{u}} (a : U ⟶ V) (b : V ⟶ W) :
    simplicialJoinBifunctor.map ((a ≫ b) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (b ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

private theorem fiberCommaIn_base (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (y : E _⦋0⦌) (s : Δ[0] ⟶ Fiber p y) :
    fiberCommaIn P p y s ≫ fiberCommaToBase P p y s =
      stdSimplex.isTerminalObj₀.from _ ≫ actualPointOvercategoryIdentity y := by
  apply (simplicialOvercategoryHomEquiv (point y) _).injective
  apply Subtype.ext
  rw [commaToBase_evaluation, identity_probe, ← Category.assoc, fiberCommaIn_evaluation,
    Category.assoc, fiberIn_base, ← Category.assoc]
  congr 1

/-- The comma inclusion is the strict pullback of the identity point in the base overcategory. -/
theorem fiberComma_isPullback (P : ObjectProperty C.HomotopyCategory) (p : C ⟶ E)
    (y : E _⦋0⦌) (s : Δ[0] ⟶ Fiber p y) :
    IsPullback (fiberCommaIn P p y s) (stdSimplex.isTerminalObj₀.from _)
      (fiberCommaToBase P p y s) (actualPointOvercategoryIdentity y) := by
  let i := inclusion P
  let j := inclusion (fiberProperty P p y)
  let σ := s ≫ fiberIn p y
  let d := fiberSourceIn P p y
  let pb := fiberSource_isPullback P p y
  have : Mono (point y) := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono (fiberIn p y) := inferInstanceAs (Mono (pullback.fst p (point y)))
  have : Mono d := pb.mono_snd_of_mono
  let lift : ∀ c : PullbackCone (fiberCommaToBase P p y s) (actualPointOvercategoryIdentity y),
      c.pt ⟶ relativeLink j s := fun c ↦ by
    let f := simplicialJoinBifunctor.map (c.fst ×ₘ 𝟙 _) ≫ linkEvaluation i σ
    have hf : f ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ point y := by
      rw [Category.assoc, ← commaToBase_evaluation P p σ (fiberPoint_base p y s),
        c.condition, identity_probe]
    let g : simplicialJoin c.pt (Δ[0] : SSet.{u}) ⟶ Fiber p y :=
      pullback.lift f (stdSimplex.isTerminalObj₀.from _) hf
    have hg₁ : simplicialJoinInr _ _ ≫ g = s := by
      apply (cancel_mono (fiberIn p y)).1
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, simplicialJoinInr_naturality,
        Category.id_comp, linkEvaluation_inr]
    have hg₀ : (simplicialJoinInl _ _ ≫ g) ≫ fiberIn p y =
        (c.fst ≫ linkProjection i σ) ≫ i := by
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, simplicialJoinInl_naturality,
        Category.assoc, linkEvaluation_inl, Category.assoc]
    let a := pb.lift _ _ hg₀
    refine pullback.lift ((simplicialOvercategoryHomEquiv s c.pt).symm ⟨g, hg₁⟩) a ?_
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact (pb.lift_fst _ _ _).symm
  have hLift₀ (c : PullbackCone (fiberCommaToBase P p y s) (actualPointOvercategoryIdentity y)) :
      lift c ≫ fiberCommaIn P p y s = c.fst := by
    apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv σ c.pt).injective
      apply Subtype.ext
      rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe, joinMap_comp, Category.assoc,
        fiberCommaIn_evaluation, ← Category.assoc, linkEvaluation_on_probe]
      dsimp only [lift]
      rw [pullback.lift_fst, Equiv.apply_symm_apply, pullback.lift_fst]
    · change (lift c ≫ fiberCommaIn P p y s) ≫ linkProjection i σ = c.fst ≫ linkProjection i σ
      rw [Category.assoc, fiberCommaIn_projection]
      dsimp only [lift]
      rw [pullback.lift_snd_assoc, IsPullback.lift_snd]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fiberCommaIn_base P p y s) lift
    hLift₀ (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  intro c a ha _
  have h : a ≫ fiberCommaIn P p y s = lift c ≫ fiberCommaIn P p y s :=
    ha.trans (hLift₀ c).symm
  apply pullback.hom_ext
  · apply (simplicialOvercategoryHomEquiv s c.pt).injective
    apply Subtype.ext
    rw [← linkEvaluation_on_probe, ← linkEvaluation_on_probe]
    apply (cancel_mono (fiberIn p y)).1
    rw [Category.assoc, Category.assoc, ← fiberCommaIn_evaluation P p y s,
      ← Category.assoc, ← Category.assoc, ← joinMap_comp, ← joinMap_comp, h]
  · change a ≫ linkProjection j s = lift c ≫ linkProjection j s
    apply (cancel_mono d).1
    rw [Category.assoc, Category.assoc, ← fiberCommaIn_projection P p y s,
      ← Category.assoc, ← Category.assoc, h]

private theorem identity_isRightAnodyne [E.Quasicategory] (y : E _⦋0⦌) :
    IsRightAnodyne (actualPointOvercategoryIdentity y) := by
  open LeanFormalizations.Quasicategories in
  let a : Arrow.mk (actualPointOvercategoryIdentity y) ≅
      Arrow.mk (SSet.const (X := Δ[0]) (pointOvercategoryIdentity y)) :=
    Arrow.isoMk (Iso.refl _) (simplicialOvercategoryIsoShared (point y))
    (by
      change 𝟙 _ ≫ SSet.const (pointOvercategoryIdentity y) =
        actualPointOvercategoryIdentity y ≫ (simplicialOvercategoryIsoShared (point y)).hom
      rw [Category.id_comp, actualPointOvercategoryIdentity_shared])
  rw [isRightAnodyne_iff_rightAnodyneExtensions]
  exact (rightFibrations.llp.arrow_mk_iso_iff a).2
    (isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point

private theorem rightAnodyne_of_smooth_pullback {X' X Y' Y : SSet.{u}}
    {i : X' ⟶ X} {j : Y' ⟶ Y} {p' : X' ⟶ Y'} {p : X ⟶ Y}
    (sq : IsPullback i p' p j) (hp : IsSmooth p) (hj : IsRightAnodyne j) :
    IsRightAnodyne i := by
  let k : Over.mk j ⟶ Over.mk (𝟙 Y) := Over.homMk j (Category.comp_id _)
  have h := hp k hj
  let e := sq.flip.isoPullback
  let f := (IsPullback.of_id_snd (f := p)).isoPullback
  have hm₀ : ((Over.pullback p).map k).left ≫ pullback.fst (𝟙 Y) p =
      pullback.fst j p ≫ j := by
    exact (congrArg (· ≫ pullback.fst (𝟙 Y) p)
      (Over.pullback_map_left p (Over.mk j) (k := k))).trans (pullback.lift_fst _ _ _)
  have hm₁ : ((Over.pullback p).map k).left ≫ pullback.snd (𝟙 Y) p =
      pullback.snd j p := Over.w _
  let a : Arrow.mk i ≅ Arrow.mk ((Over.pullback p).map k).left :=
    Arrow.isoMk e f (by
      change e.hom ≫ ((Over.pullback p).map k).left = i ≫ f.hom
      apply pullback.hom_ext
      · change (e.hom ≫ ((Over.pullback p).map k).left) ≫ pullback.fst (𝟙 Y) p =
          (i ≫ f.hom) ≫ pullback.fst (𝟙 Y) p
        rw [Category.assoc, hm₀, ← Category.assoc, sq.flip.isoPullback_hom_fst,
          Category.assoc, (IsPullback.of_id_snd (f := p)).isoPullback_hom_fst]
        exact sq.w.symm
      · change (e.hom ≫ ((Over.pullback p).map k).left) ≫ pullback.snd (𝟙 Y) p =
          (i ≫ f.hom) ≫ pullback.snd (𝟙 Y) p
        rw [Category.assoc, hm₁, sq.flip.isoPullback_hom_snd, Category.assoc,
          (IsPullback.of_id_snd (f := p)).isoPullback_hom_snd, Category.comp_id])
  rw [isRightAnodyne_iff_rightAnodyneExtensions] at h ⊢
  exact (LeanFormalizations.Quasicategories.rightFibrations.llp.arrow_mk_iso_iff a).2 h

/-- The actual comma inclusion is right anodyne by smooth base change. -/
theorem isRightAnodyne_fiberCommaIn [E.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    {p : C ⟶ E} {q : (fullSubcategory C P : SSet.{u}) ⟶ E} (w : inclusion P ≫ p = q)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hi : ∀ e, IsCocartesianEdge q e → IsCocartesianEdge p (e ≫ inclusion P))
    (y : E _⦋0⦌) (s : Δ[0] ⟶ Fiber p y) :
    IsRightAnodyne (fiberCommaIn P p y s) :=
  rightAnodyne_of_smooth_pullback (fiberComma_isPullback P p y s)
    (isSmooth_of_isCocartesianFibration
      (isCocartesianFibration_commaToBase P w hp hq hi _ (fiberPoint_base p y s)))
    (identity_isRightAnodyne y)

private theorem fiber_quasicategory {p : C ⟶ E} (hp : IsCocartesianFibration p)
    (y : E _⦋0⦌) : (Fiber p y).Quasicategory := by
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  have : InnerFibration (pullback.snd p (point y)) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isCocartesianFibration_iff_shared _).1 hp).1⟩
  exact quasicategory_of_innerFibration (pullback.snd p (point y))

/-- The pointwise colimit of the total comma cone is equivalent to the pointwise colimit in
the strict fiber at the same vertex. -/
theorem isPointwiseLeftKan_iff_fibers [E.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    {p : C ⟶ E} {q : (fullSubcategory C P : SSet.{u}) ⟶ E} (w : inclusion P ≫ p = q)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hi : ∀ e, IsCocartesianEdge q e → IsCocartesianEdge p (e ≫ inclusion P)) (F : C ⟶ D) :
    IsPointwiseLeftKan P F ↔
      ∀ y : E _⦋0⦌, IsPointwiseLeftKan (fiberProperty P p y) (fiberIn p y ≫ F) := by
  have h (y : E _⦋0⦌) (x : (Fiber p y) _⦋0⦌) :
      IsColimitDiagram (inducedCommaCone P F ((fiberIn p y).app (op ⦋0⦌) x)) ↔
        IsColimitDiagram (inducedCommaCone (fiberProperty P p y) (fiberIn p y ≫ F) x) := by
    let s := SSet.yonedaEquiv.symm x
    have hs : SSet.yonedaEquiv.symm ((fiberIn p y).app (op ⦋0⦌) x) = s ≫ fiberIn p y := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hc := isColimitDiagram_restrict_iff
      (isCofinal_of_isRightAnodyne (isRightAnodyne_fiberCommaIn P w hp hq hi y s))
      (linkEvaluation (inclusion P) (s ≫ fiberIn p y) ≫ F)
    rw [fiberCommaIn_evaluation_assoc] at hc
    change IsColimitDiagram (linkEvaluation (inclusion P)
      (SSet.yonedaEquiv.symm ((fiberIn p y).app (op ⦋0⦌) x)) ≫ F) ↔
      IsColimitDiagram (linkEvaluation (inclusion (fiberProperty P p y)) s ≫ fiberIn p y ≫ F)
    rw [hs]
    exact hc
  refine ⟨fun H y x ↦ (h y x).1 (H _), fun H x ↦ ?_⟩
  let y := p.app (op ⦋0⦌) x
  let a := SSet.yonedaEquiv.symm x
  have ha : a ≫ p = (𝟙 (Δ[0] : SSet.{u})) ≫ point y := by
    apply SSet.yonedaEquiv.injective
    rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  let z := SSet.yonedaEquiv (pullback.lift a (𝟙 _) ha)
  have hz : (fiberIn p y).app (op ⦋0⦌) z = x := by
    change (pullback.fst p (point y)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (pullback.lift a (𝟙 _) ha)) = x
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  rw [← hz]
  exact (h y z).2 (H y z)

/-- **HTT Lemma 4.3.3.9.** The identity extension of the actual restriction along a full
inclusion over the base is an ordinary left Kan extension exactly when the identity
extension of each actual fiber restriction is an ordinary left Kan extension. -/
theorem identityLeftExtension_isLeftKan_iff_fibers [C.Quasicategory] [E.Quasicategory]
    [D.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    {p : C ⟶ E} {q : (fullSubcategory C P : SSet.{u}) ⟶ E} (w : inclusion P ≫ p = q)
    (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (hi : ∀ e, IsCocartesianEdge q e → IsCocartesianEdge p (e ≫ inclusion P)) (F : C ⟶ D) :
    (identityLeftExtension P F).IsLeftKan ↔
      ∀ y : E _⦋0⦌,
        (identityLeftExtension (fiberProperty P p y) (fiberIn p y ≫ F)).IsLeftKan := by
  rw [identityLeftExtension_isLeftKan_iff, isPointwiseLeftKan_iff_fibers P w hp hq hi]
  exact forall_congr' fun y ↦ by
    let := fiber_quasicategory hp y
    exact (identityLeftExtension_isLeftKan_iff _ _).symm

end

end HigherToposTheory.FiberwiseLeftKanExtension
