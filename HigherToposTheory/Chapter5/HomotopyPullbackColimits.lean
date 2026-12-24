module

public import HigherToposTheory.Chapter2.SliceEquivalences
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter5.DiagramCorepresentingCones
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter2.FibrationClasses
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter2.InfinityColimits

/-!
# Colimits and limits in Joyal homotopy pullbacks

[HTT Lemmas 5.4.5.4 and 5.4.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=454),
April 2017 edition, printed pp. 436–437.

1. `IsJoyalHomotopyCartesian.undercategory` (**HTT Lemma 5.4.5.4**): taking
   undercategories along a diagram `f : K ⟶ P` preserves Joyal homotopy Cartesian squares of
   quasicategories.
2. `IsJoyalHomotopyCartesian.colimits` (**HTT Lemma 5.4.5.5**): if `X` and `B` admit
   `K`-colimits and `p : X ⟶ Y`, `q : B ⟶ Y` preserve them, then `P` admits `K`-colimits and
   a cocone `c : K▷ ⟶ P` is a colimit diagram if and only if `c ≫ a` and `c ≫ b` are colimit
   diagrams.
3. `IsJoyalHomotopyCartesian.op` and `IsJoyalHomotopyCartesian.limits`: the dual statement for
   `K`-limits in a Joyal homotopy pullback of quasicategories.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K P X B Y : SSet.{u}}

/-! ### Undercategory postcomposition with target identification -/

theorem simplicialUndercategoryPostcomp_eq_change {K X Y : SSet.{u}} (f : K ⟶ X) (p : X ⟶ Y) :
    simplicialUndercategoryPostcomp f p =
      simplicialUndercategoryChange (r := f ≫ p) f (𝟙 K) p (Category.id_comp _) := by
  apply (simplicialUndercategoryHomEquiv (f ≫ p) _).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialUndercategoryPostcomp f p),
    simplicialUndercategoryHomEquiv_postcomp,
    ← Category.id_comp (simplicialUndercategoryChange (r := f ≫ p) f (𝟙 K) p (Category.id_comp _)),
    simplicialUndercategoryHomEquiv_change]
  have hId : (𝟙 K ×ₘ 𝟙 (simplicialUndercategory f)) = 𝟙 (K, simplicialUndercategory f) := rfl
  rw [hId, simplicialJoinBifunctor.map_id, Category.id_comp]

/-- With the identity identification, `simplicialUndercategoryPostcompTo` is plain
postcomposition. -/
theorem simplicialUndercategoryPostcompTo_rfl {K X Y : SSet.{u}} (f : K ⟶ X) (p : X ⟶ Y) :
    simplicialUndercategoryPostcompTo f p rfl = simplicialUndercategoryPostcomp f p :=
  (simplicialUndercategoryPostcomp_eq_change f p).symm

/-- `simplicialUndercategoryPostcompTo` is postcomposition followed by the identification of
the target diagram. -/
theorem simplicialUndercategoryPostcompTo_eq {K X Y : SSet.{u}} (f : K ⟶ X) {g : K ⟶ Y}
    (p : X ⟶ Y) (hp : f ≫ p = g) :
    simplicialUndercategoryPostcompTo f p hp =
      simplicialUndercategoryPostcomp f p ≫ eqToHom (congrArg simplicialUndercategory hp) := by
  subst hp
  rw [eqToHom_refl, Category.comp_id, simplicialUndercategoryPostcompTo_rfl]

theorem simplicialUndercategoryVertexEquiv_postcompTo {K X Y : SSet.{u}} (f : K ⟶ X) {g : K ⟶ Y}
    (p : X ⟶ Y) (hp : f ≫ p = g) (v : (simplicialUndercategory f) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv g
      ((simplicialUndercategoryPostcompTo f p hp).app (op ⦋0⦌) v)).val =
      (simplicialUndercategoryVertexEquiv f v).val ≫ p := by
  subst hp
  rw [simplicialUndercategoryPostcompTo_rfl]
  exact simplicialUndercategoryVertexEquiv_postcomp f p v

theorem simplicialUndercategoryPostcompTo_comp {K X Y Z : SSet.{u}}
    (f : K ⟶ X) {g : K ⟶ Y} {h : K ⟶ Z} (p : X ⟶ Y) (q : Y ⟶ Z)
    (hp : f ≫ p = g) (hq : g ≫ q = h) :
    simplicialUndercategoryPostcompTo f p hp ≫ simplicialUndercategoryPostcompTo g q hq =
      simplicialUndercategoryPostcompTo f (p ≫ q) (by rw [← Category.assoc, hp, hq]) := by
  apply (simplicialUndercategoryHomEquiv h _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_postcompTo,
    ← Category.id_comp (simplicialUndercategoryPostcompTo f p hp),
    simplicialUndercategoryHomEquiv_postcompTo,
    ← Category.id_comp (simplicialUndercategoryPostcompTo f (p ≫ q) _),
    simplicialUndercategoryHomEquiv_postcompTo, Category.assoc]

theorem simplicialUndercategory_eqToHom_postcompTo {K X Y : SSet.{u}} {f₁ f₂ : K ⟶ X}
    {g₁ g₂ : K ⟶ Y} (p : X ⟶ Y) (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hp₁ : f₁ ≫ p = g₁) (hp₂ : f₂ ≫ p = g₂) :
    simplicialUndercategoryPostcompTo f₁ p hp₁ ≫ eqToHom (congrArg simplicialUndercategory hg) =
      eqToHom (congrArg simplicialUndercategory hf) ≫ simplicialUndercategoryPostcompTo f₂ p hp₂ := by
  subst hf; subst hg
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

theorem categoricalFibrations_simplicialUndercategoryPostcompTo {K X Y : SSet.{u}}
    (f : K ⟶ X) {g : K ⟶ Y} (p : X ⟶ Y) (hp : f ≫ p = g)
    (hfib : SSet.categoricalFibrations p) :
    SSet.categoricalFibrations (simplicialUndercategoryPostcompTo f p hp) := by
  subst hp
  rw [simplicialUndercategoryPostcompTo_rfl]
  exact categoricalFibrations_simplicialUndercategoryPostcomp f hfib

theorem categoricalEquivalences_simplicialUndercategoryPostcompTo {K X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    (f : K ⟶ X) {g : K ⟶ Y} (p : X ⟶ Y) (hp : f ≫ p = g)
    (he : SSet.categoricalEquivalences p) :
    SSet.categoricalEquivalences (simplicialUndercategoryPostcompTo f p hp) := by
  subst hp
  rw [simplicialUndercategoryPostcompTo_rfl, simplicialUndercategoryPostcomp_eq_change]
  exact categoricalEquivalences_simplicialUndercategoryChange f p he

/-! ### Strict pullbacks of undercategories and HTT Lemma 5.4.5.4 -/

/-- Undercategories preserve strict pullback squares in `SSet`. -/
theorem isPullback_simplicialUndercategory {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsPullback a b p q) (f : K ⟶ P) :
    IsPullback
      (simplicialUndercategoryPostcomp f a)
      (simplicialUndercategoryPostcomp f b)
      (simplicialUndercategoryPostcomp (f ≫ a) p)
      (simplicialUndercategoryPostcompTo (f ≫ b) q (by rw [Category.assoc, Category.assoc, sq.w])) := by
  have hComm : simplicialUndercategoryPostcomp f a ≫ simplicialUndercategoryPostcomp (f ≫ a) p =
      simplicialUndercategoryPostcomp f b ≫
        simplicialUndercategoryPostcompTo (f ≫ b) q (by rw [Category.assoc, Category.assoc, sq.w]) := by
    apply (simplicialUndercategoryHomEquiv ((f ≫ a) ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_postcompTo,
      ← Category.id_comp (simplicialUndercategoryPostcomp f a),
      simplicialUndercategoryHomEquiv_postcomp,
      ← Category.id_comp (simplicialUndercategoryPostcomp f b),
      simplicialUndercategoryHomEquiv_postcomp, Category.assoc, Category.assoc, sq.w]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hComm ?_ ?_ ?_ ?_)
  · intro s
    let fstM := (simplicialUndercategoryHomEquiv (f ≫ a) s.pt s.fst)
    let sndM := (simplicialUndercategoryHomEquiv (f ≫ b) s.pt s.snd)
    have hw : fstM.val ≫ p = sndM.val ≫ q := by
      have hC := congrArg (fun m ↦ (simplicialUndercategoryHomEquiv ((f ≫ a) ≫ p) s.pt m).val) s.condition
      rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_postcompTo] at hC
      exact hC
    refine (simplicialUndercategoryHomEquiv f s.pt).symm ⟨sq.lift fstM.val sndM.val hw, ?_⟩
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst]; exact fstM.property
    · rw [Category.assoc, sq.lift_snd]; exact sndM.property
  · intro s
    apply (simplicialUndercategoryHomEquiv (f ≫ a) s.pt).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, Equiv.apply_symm_apply, sq.lift_fst]
  · intro s
    apply (simplicialUndercategoryHomEquiv (f ≫ b) s.pt).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, Equiv.apply_symm_apply, sq.lift_snd]
  · intro s m hm1 hm2
    apply (simplicialUndercategoryHomEquiv f s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply sq.hom_ext
    · rw [sq.lift_fst, ← simplicialUndercategoryHomEquiv_postcomp, hm1]
    · rw [sq.lift_snd, ← simplicialUndercategoryHomEquiv_postcomp, hm2]

/-- **HTT Lemma 5.4.5.4.** Taking undercategories along a diagram `f : K ⟶ P` preserves
Joyal homotopy Cartesian squares of quasicategories. -/
theorem IsJoyalHomotopyCartesian.undercategory
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q) (f : K ⟶ P) :
    IsJoyalHomotopyCartesian
      (simplicialUndercategoryPostcomp f a)
      (simplicialUndercategoryPostcomp f b)
      (simplicialUndercategoryPostcomp (f ≫ a) p)
      (simplicialUndercategoryPostcompTo (f ≫ b) q (by rw [Category.assoc, Category.assoc, sq.w])) := by
  obtain ⟨sq₀, X', B', hB', p', q', i, j, hi, hj, hf, he, he', hgap⟩ := sq
  let : InnerFibration p' :=
    ((quasicategoryIsofibrations_iff p').1 ((categoricalFibrations_iff_quasicategoryIsofibrations p').1 hf)).1
  let : X'.Quasicategory := quasicategory_of_innerFibration p'
  let T := pullback p' q'
  let pb := IsPullback.of_hasPullback p' q'
  let : InnerFibration (pullback.snd p' q') :=
    ((quasicategoryIsofibrations_iff _).1 (quasicategoryIsofibrations.of_isPullback pb
      ((categoricalFibrations_iff_quasicategoryIsofibrations p').1 hf))).1
  let : T.Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  let gap : P ⟶ T := joyalPullbackGap sq₀ i j hi hj
  let fX' : K ⟶ X' := f ≫ a ≫ i
  let fB' : K ⟶ B' := f ≫ b ≫ j
  have hp'Eq : fX' ≫ p' = (f ≫ a) ≫ p := by
    dsimp only [fX']; rw [Category.assoc, Category.assoc, hi, ← Category.assoc]
  have hq'Eq : fB' ≫ q' = (f ≫ a) ≫ p := by
    dsimp only [fB']; rw [Category.assoc, Category.assoc, hj, ← sq₀.w, ← Category.assoc]
  let pU' : simplicialUndercategory fX' ⟶ simplicialUndercategory ((f ≫ a) ≫ p) :=
    simplicialUndercategoryPostcompTo fX' p' hp'Eq
  let qU' : simplicialUndercategory fB' ⟶ simplicialUndercategory ((f ≫ a) ≫ p) :=
    simplicialUndercategoryPostcompTo fB' q' hq'Eq
  let iU : simplicialUndercategory (f ≫ a) ⟶ simplicialUndercategory fX' :=
    simplicialUndercategoryPostcompTo (f ≫ a) i (Category.assoc f a i)
  let jU : simplicialUndercategory (f ≫ b) ⟶ simplicialUndercategory fB' :=
    simplicialUndercategoryPostcompTo (f ≫ b) j (Category.assoc f b j)
  have hiU : iU ≫ pU' = simplicialUndercategoryPostcomp (f ≫ a) p := by
    dsimp only [iU, pU']
    rw [simplicialUndercategoryPostcompTo_comp]
    apply (simplicialUndercategoryHomEquiv ((f ≫ a) ≫ p) _).injective
    apply Subtype.ext
    rw [← Category.id_comp (simplicialUndercategoryPostcompTo _ _ _),
      simplicialUndercategoryHomEquiv_postcompTo,
      ← Category.id_comp (simplicialUndercategoryPostcomp _ _),
      simplicialUndercategoryHomEquiv_postcomp, hi]
  have hjU : jU ≫ qU' =
      simplicialUndercategoryPostcompTo (f ≫ b) q (by rw [Category.assoc, Category.assoc, sq₀.w]) := by
    dsimp only [jU, qU']
    rw [simplicialUndercategoryPostcompTo_comp]
    apply (simplicialUndercategoryHomEquiv ((f ≫ a) ≫ p) _).injective
    apply Subtype.ext
    rw [← Category.id_comp (simplicialUndercategoryPostcompTo _ _ _),
      simplicialUndercategoryHomEquiv_postcompTo,
      ← Category.id_comp (simplicialUndercategoryPostcompTo _ _ _),
      simplicialUndercategoryHomEquiv_postcompTo, hj]
  have hCommU : simplicialUndercategoryPostcomp f a ≫ simplicialUndercategoryPostcomp (f ≫ a) p =
      simplicialUndercategoryPostcomp f b ≫
        simplicialUndercategoryPostcompTo (f ≫ b) q (by rw [Category.assoc, Category.assoc, sq₀.w]) := by
    apply (simplicialUndercategoryHomEquiv ((f ≫ a) ≫ p) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_postcompTo,
      ← Category.id_comp (simplicialUndercategoryPostcomp f a),
      simplicialUndercategoryHomEquiv_postcomp,
      ← Category.id_comp (simplicialUndercategoryPostcomp f b),
      simplicialUndercategoryHomEquiv_postcomp, Category.assoc, Category.assoc, sq₀.w]
  refine ⟨⟨hCommU⟩, simplicialUndercategory fX', simplicialUndercategory fB',
    quasicategory_simplicialUndercategory fB', pU', qU', iU, jU, hiU, hjU,
    categoricalFibrations_simplicialUndercategoryPostcompTo fX' p' hp'Eq hf,
    categoricalEquivalences_simplicialUndercategoryPostcompTo (f ≫ a) i _ he,
    categoricalEquivalences_simplicialUndercategoryPostcompTo (f ≫ b) j _ he', ?_⟩
  let fT : K ⟶ T := f ≫ gap
  have hTfst : fT ≫ pullback.fst p' q' = fX' := by
    dsimp only [fT, fX', gap]; rw [Category.assoc, joyalPullbackGap_fst]
  have hTsnd : fT ≫ pullback.snd p' q' = fB' := by
    dsimp only [fT, fB', gap]; rw [Category.assoc, joyalPullbackGap_snd]
  have hpbU := isPullback_simplicialUndercategory pb fT
  let eX' : simplicialUndercategory (fT ≫ pullback.fst p' q') ≅ simplicialUndercategory fX' :=
    eqToIso (congrArg simplicialUndercategory hTfst)
  let eB' : simplicialUndercategory (fT ≫ pullback.snd p' q') ≅ simplicialUndercategory fB' :=
    eqToIso (congrArg simplicialUndercategory hTsnd)
  let eY : simplicialUndercategory ((fT ≫ pullback.fst p' q') ≫ p') ≅
      simplicialUndercategory ((f ≫ a) ≫ p) :=
    eqToIso (congrArg simplicialUndercategory (by rw [hTfst, hp'Eq]))
  have hpbU' : IsPullback
      (simplicialUndercategoryPostcomp fT (pullback.fst p' q') ≫ eX'.hom)
      (simplicialUndercategoryPostcomp fT (pullback.snd p' q') ≫ eB'.hom) pU' qU' := by
    refine hpbU.of_iso (Iso.refl _) eX' eB' eY ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
    · simp only [Iso.refl_hom, Category.id_comp]
    · exact simplicialUndercategory_eqToHom_postcompTo p' hTfst (by rw [hTfst, hp'Eq]) rfl hp'Eq
    · exact simplicialUndercategory_eqToHom_postcompTo q' hTsnd (by rw [hTfst, hp'Eq])
        (by dsimp only [fT]; simp only [Category.assoc, pb.w]) hq'Eq
  have hGapEq : joyalPullbackGap ⟨hCommU⟩ iU jU hiU hjU =
      simplicialUndercategoryPostcomp f gap ≫ hpbU'.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      have hLeg : simplicialUndercategoryPostcomp fT (pullback.fst p' q') ≫ eX'.hom =
          simplicialUndercategoryPostcompTo fT (pullback.fst p' q') hTfst :=
        (simplicialUndercategoryPostcompTo_eq _ _ _).symm
      rw [hLeg, ← simplicialUndercategoryPostcompTo_rfl f a,
        ← simplicialUndercategoryPostcompTo_rfl f gap]
      rw [simplicialUndercategoryPostcompTo_comp, simplicialUndercategoryPostcompTo_comp]
      apply (simplicialUndercategoryHomEquiv fX' _).injective
      apply Subtype.ext
      rw [← Category.id_comp (simplicialUndercategoryPostcompTo _ _ _),
        simplicialUndercategoryHomEquiv_postcompTo,
        ← Category.id_comp (simplicialUndercategoryPostcompTo _ _ _),
        simplicialUndercategoryHomEquiv_postcompTo, joyalPullbackGap_fst]
    · rw [joyalPullbackGap_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
      have hLeg : simplicialUndercategoryPostcomp fT (pullback.snd p' q') ≫ eB'.hom =
          simplicialUndercategoryPostcompTo fT (pullback.snd p' q') hTsnd :=
        (simplicialUndercategoryPostcompTo_eq _ _ _).symm
      rw [hLeg, ← simplicialUndercategoryPostcompTo_rfl f b,
        ← simplicialUndercategoryPostcompTo_rfl f gap]
      rw [simplicialUndercategoryPostcompTo_comp, simplicialUndercategoryPostcompTo_comp]
      apply (simplicialUndercategoryHomEquiv fB' _).injective
      apply Subtype.ext
      rw [← Category.id_comp (simplicialUndercategoryPostcompTo _ _ _),
        simplicialUndercategoryHomEquiv_postcompTo,
        ← Category.id_comp (simplicialUndercategoryPostcompTo _ _ _),
        simplicialUndercategoryHomEquiv_postcompTo, joyalPullbackGap_snd]
  rw [hGapEq]
  refine SSet.categoricalEquivalences.comp_mem _ _ ?_ (SSet.categoricalEquivalences.of_isIso _)
  rw [simplicialUndercategoryPostcomp_eq_change]
  exact categoricalEquivalences_simplicialUndercategoryChange f gap hgap

/-! ### HTT Lemma 5.4.5.5: colimits in Joyal homotopy pullbacks -/

/-- **HTT Lemma 5.4.5.5.** In a Joyal homotopy Cartesian square of quasicategories where `X`
and `B` admit all `K`-colimits and `p`, `q` preserve `K`-colimits:
1. A cocone `c : K▷ ⟶ P` is a colimit diagram if and only if `c ≫ a` and `c ≫ b` are colimit
   diagrams (in particular `a` and `b` preserve `K`-colimits).
2. Every diagram `f : K ⟶ P` admits a colimit diagram in `P`. -/
theorem IsJoyalHomotopyCartesian.colimits
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q) (K : SSet.{u})
    (hX : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hB : ∀ d : K ⟶ B, ∃ c : simplicialRightCone K ⟶ B,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hp : ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c → IsColimitDiagram (c ≫ p))
    (hq : ∀ c : simplicialRightCone K ⟶ B, IsColimitDiagram c → IsColimitDiagram (c ≫ q)) :
    (∀ c : simplicialRightCone K ⟶ P,
      IsColimitDiagram c ↔ IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b)) ∧
    (∀ f : K ⟶ P, ∃ c : simplicialRightCone K ⟶ P,
      simplicialRightConeDiagram.app K ≫ c = f ∧ IsColimitDiagram c) := by
  have hFor (f : K ⟶ P) :
      (∀ v : (simplicialUndercategory f) _⦋0⦌,
        IsInitial (simplicialUndercategory f) v ↔
          IsInitial (simplicialUndercategory (f ≫ a))
            ((simplicialUndercategoryPostcomp f a).app (op ⦋0⦌) v) ∧
          IsInitial (simplicialUndercategory (f ≫ b))
            ((simplicialUndercategoryPostcomp f b).app (op ⦋0⦌) v)) ∧
      (∃ v : (simplicialUndercategory f) _⦋0⦌, IsInitial (simplicialUndercategory f) v) := by
    let : (simplicialUndercategory f).Quasicategory := quasicategory_simplicialUndercategory f
    let : (simplicialUndercategory (f ≫ a)).Quasicategory :=
      quasicategory_simplicialUndercategory (f ≫ a)
    let : (simplicialUndercategory (f ≫ b)).Quasicategory :=
      quasicategory_simplicialUndercategory (f ≫ b)
    let : (simplicialUndercategory ((f ≫ a) ≫ p)).Quasicategory :=
      quasicategory_simplicialUndercategory ((f ≫ a) ≫ p)
    refine (sq.undercategory f).initialObjects ?_ ?_ ?_ ?_
    · obtain ⟨c, hc, hCol⟩ := hX (f ≫ a)
      refine ⟨(simplicialUndercategoryVertexEquiv (f ≫ a)).symm ⟨c, hc⟩, ?_⟩
      change IsInfinityColimit (f ≫ a) _
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hCol
    · obtain ⟨c, hc, hCol⟩ := hB (f ≫ b)
      refine ⟨(simplicialUndercategoryVertexEquiv (f ≫ b)).symm ⟨c, hc⟩, ?_⟩
      change IsInfinityColimit (f ≫ b) _
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hCol
    · intro v hv
      change IsInfinityColimit ((f ≫ a) ≫ p) _
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
      exact hp _ ((isInfinityColimit_iff_isColimitDiagram (f ≫ a) v).1 hv)
    · intro v hv
      change IsInfinityColimit ((f ≫ a) ≫ p) _
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcompTo]
      exact hq _ ((isInfinityColimit_iff_isColimitDiagram (f ≫ b) v).1 hv)
  refine ⟨fun c ↦ ?_, fun f ↦ ?_⟩
  · let f : K ⟶ P := simplicialRightConeDiagram.app K ≫ c
    let v : (simplicialUndercategory f) _⦋0⦌ := (simplicialUndercategoryVertexEquiv f).symm ⟨c, rfl⟩
    have h1 : IsColimitDiagram c ↔ IsInitial (simplicialUndercategory f) v := by
      change _ ↔ IsInfinityColimit f v
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    have h2 : IsColimitDiagram (c ≫ a) ↔
        IsInitial (simplicialUndercategory (f ≫ a)) ((simplicialUndercategoryPostcomp f a).app (op ⦋0⦌) v) := by
      change _ ↔ IsInfinityColimit (f ≫ a) _
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
      dsimp only [v]; rw [Equiv.apply_symm_apply]
    have h3 : IsColimitDiagram (c ≫ b) ↔
        IsInitial (simplicialUndercategory (f ≫ b)) ((simplicialUndercategoryPostcomp f b).app (op ⦋0⦌) v) := by
      change _ ↔ IsInfinityColimit (f ≫ b) _
      rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
      dsimp only [v]; rw [Equiv.apply_symm_apply]
    rw [h1, h2, h3]
    exact (hFor f).1 v
  · obtain ⟨v, hv⟩ := (hFor f).2
    exact ⟨(simplicialUndercategoryVertexEquiv f v).val,
      (simplicialUndercategoryVertexEquiv f v).property,
      (isInfinityColimit_iff_isColimitDiagram f v).1 hv⟩

/-! ### Opposite invariance and dual of HTT Lemma 5.4.5.5 for limits -/

/-- The opposite of a Joyal homotopy Cartesian square is Joyal homotopy Cartesian. -/
theorem IsJoyalHomotopyCartesian.op {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q) :
    IsJoyalHomotopyCartesian (opFunctor.map a) (opFunctor.map b)
      (opFunctor.map p) (opFunctor.map q) := by
  obtain ⟨sq₀, X', B', hB', p', q', i, j, hi, hj, hf, he, he', hgap⟩ := sq
  let : PreservesLimits opFunctor.{u} :=
    opEquivalence.{u}.symm.toAdjunction.rightAdjoint_preservesLimits
  have hwOp : opFunctor.map a ≫ opFunctor.map p = opFunctor.map b ≫ opFunctor.map q := by
    rw [← opFunctor.map_comp, ← opFunctor.map_comp, sq₀.w]
  have hiOp : opFunctor.map i ≫ opFunctor.map p' = opFunctor.map p := by
    rw [← opFunctor.map_comp, hi]
  have hjOp : opFunctor.map j ≫ opFunctor.map q' = opFunctor.map q := by
    rw [← opFunctor.map_comp, hj]
  refine ⟨⟨hwOp⟩, X'.op, B'.op, quasicategory_op, opFunctor.map p', opFunctor.map q',
    opFunctor.map i, opFunctor.map j, hiOp, hjOp,
    (categoricalFibrations_op_iff p').2 hf,
    (SSet.categoricalEquivalences_op_iff i).2 he,
    (SSet.categoricalEquivalences_op_iff j).2 he', ?_⟩
  let ePb : (pullback p' q').op ≅ pullback (opFunctor.map p') (opFunctor.map q') :=
    PreservesPullback.iso opFunctor.{u} p' q'
  have hGapOp : joyalPullbackGap ⟨hwOp⟩ (opFunctor.map i) (opFunctor.map j) hiOp hjOp =
      opFunctor.map (joyalPullbackGap sq₀ i j hi hj) ≫ ePb.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc]
      dsimp only [ePb]
      rw [PreservesPullback.iso_hom_fst, ← opFunctor.map_comp, ← opFunctor.map_comp, joyalPullbackGap_fst]
    · rw [joyalPullbackGap_snd, Category.assoc]
      dsimp only [ePb]
      rw [PreservesPullback.iso_hom_snd, ← opFunctor.map_comp, ← opFunctor.map_comp, joyalPullbackGap_snd]
  rw [hGapOp]
  exact SSet.categoricalEquivalences.comp_mem _ _
    ((SSet.categoricalEquivalences_op_iff _).2 hgap) (SSet.categoricalEquivalences.of_isIso _)

/-- **Dual of HTT Lemma 5.4.5.5 (limits).** In a Joyal homotopy Cartesian square of
quasicategories where `X` and `B` admit all `K`-limits and `p`, `q` preserve `K`-limits:
1. A cone `c : K◁ ⟶ P` is a limit diagram if and only if `c ≫ a` and `c ≫ b` are limit
   diagrams (in particular `a` and `b` preserve `K`-limits).
2. Every diagram `f : K ⟶ P` admits a limit diagram in `P`. -/
theorem IsJoyalHomotopyCartesian.limits
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (sq : IsJoyalHomotopyCartesian a b p q) (K : SSet.{u})
    (hX : ∀ d : K ⟶ X, ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c)
    (hB : ∀ d : K ⟶ B, ∃ c : simplicialLeftCone K ⟶ B,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c)
    (hp : ∀ c : simplicialLeftCone K ⟶ X, IsLimitDiagram c → IsLimitDiagram (c ≫ p))
    (hq : ∀ c : simplicialLeftCone K ⟶ B, IsLimitDiagram c → IsLimitDiagram (c ≫ q)) :
    (∀ c : simplicialLeftCone K ⟶ P,
      IsLimitDiagram c ↔ IsLimitDiagram (c ≫ a) ∧ IsLimitDiagram (c ≫ b)) ∧
    (∀ f : K ⟶ P, ∃ c : simplicialLeftCone K ⟶ P,
      simplicialLeftConeDiagram.app K ≫ c = f ∧ IsLimitDiagram c) := by
  let : P.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let eOp := SSet.opFunctorCompOpFunctorIso.{u}
  have unopCone {C : SSet.{u}} (cOp : simplicialRightCone K.op ⟶ C.op) :
      ∃ c : simplicialLeftCone K ⟶ C, oppositeLimitConeDiagram c = cOp := by
    let c : simplicialLeftCone K ⟶ C :=
      (eOp.app (simplicialLeftCone K)).inv ≫
        opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ cOp) ≫ (eOp.app C).hom
    refine ⟨c, ?_⟩
    dsimp only [oppositeLimitConeDiagram, c]
    rw [opFunctor.map_comp, opFunctor.map_comp]
    have hNat : opFunctor.map (opFunctor.map ((simplicialLeftConeOpIso K).hom ≫ cOp)) ≫
        (eOp.app C.op).hom =
        (eOp.app (simplicialLeftCone K).op).hom ≫ ((simplicialLeftConeOpIso K).hom ≫ cOp) :=
      eOp.hom.naturality _
    have hInv : opFunctor.map (eOp.app (simplicialLeftCone K)).inv =
        (eOp.app (simplicialLeftCone K).op).inv := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have hHom : opFunctor.map (eOp.app C).hom = (eOp.app C.op).hom := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hInv, hHom, hNat, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  have hOpDiagram {C : SSet.{u}} (dOp : K.op ⟶ C.op) :
      ∃ d : K ⟶ C, opFunctor.map d = dOp := by
    refine ⟨(eOp.app K).inv ≫ opFunctor.map dOp ≫ (eOp.app C).hom, ?_⟩
    rw [opFunctor.map_comp, opFunctor.map_comp]
    have hNat : opFunctor.map (opFunctor.map dOp) ≫ (eOp.app C.op).hom =
        (eOp.app K.op).hom ≫ dOp := eOp.hom.naturality dOp
    have hInv : opFunctor.map (eOp.app K).inv = (eOp.app K.op).inv := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have hHom : opFunctor.map (eOp.app C).hom = (eOp.app C.op).hom := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hInv, hHom, hNat, Iso.inv_hom_id_assoc]
  have hOpComp {C D : SSet.{u}} (c : simplicialLeftCone K ⟶ C) (f : C ⟶ D) :
      oppositeLimitConeDiagram c ≫ opFunctor.map f = oppositeLimitConeDiagram (c ≫ f) := by
    dsimp only [oppositeLimitConeDiagram]
    rw [Category.assoc, ← opFunctor.map_comp]
  have hOpBase {C : SSet.{u}} (c : simplicialLeftCone K ⟶ C) :
      simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram c =
        opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) := by
    dsimp only [oppositeLimitConeDiagram]
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, opFunctor.map_comp]
  have hRes := sq.op.colimits K.op
    (fun dOp ↦ by
      obtain ⟨d, rfl⟩ := hOpDiagram dOp
      obtain ⟨c, hc, hLim⟩ := hX d
      exact ⟨oppositeLimitConeDiagram c, by rw [hOpBase, hc],
        (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hLim⟩)
    (fun dOp ↦ by
      obtain ⟨d, rfl⟩ := hOpDiagram dOp
      obtain ⟨c, hc, hLim⟩ := hB d
      exact ⟨oppositeLimitConeDiagram c, by rw [hOpBase, hc],
        (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hLim⟩)
    (fun cOp hCol ↦ by
      obtain ⟨c, rfl⟩ := unopCone cOp
      rw [hOpComp]
      exact (isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ p)).1
        (hp c ((isLimitDiagram_iff_isColimitDiagram_opposite c).2 hCol)))
    (fun cOp hCol ↦ by
      obtain ⟨c, rfl⟩ := unopCone cOp
      rw [hOpComp]
      exact (isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ q)).1
        (hq c ((isLimitDiagram_iff_isColimitDiagram_opposite c).2 hCol)))
  refine ⟨fun c ↦ ?_, fun f ↦ ?_⟩
  · rw [isLimitDiagram_iff_isColimitDiagram_opposite c,
      isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ a),
      isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ b),
      ← hOpComp c a, ← hOpComp c b]
    exact hRes.1 (oppositeLimitConeDiagram c)
  · obtain ⟨cOp, hcOp, hCol⟩ := hRes.2 (opFunctor.map f)
    obtain ⟨c, rfl⟩ := unopCone cOp
    refine ⟨c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).2 hCol⟩
    apply opEquivalence.{u}.functor.map_injective
    exact (hOpBase c).symm.trans hcOp

end

end HigherToposTheory
