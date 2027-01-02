module

public import HigherToposTheory.Chapter2.CartesianFibrations
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import all HigherToposTheory.Chapter4.CategoricalEquivalenceSimplexTests
import all HigherToposTheory.Chapter2.SimplicialSliceMappingCylinder
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences

/-!
# Relative interval correspondence

The Cartesian interval correspondence for a map of Cartesian fibrations over a common base.
The comparison with the original time-zero cylinder commutes with strict base change.
-/

section

section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianIntervalCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})

variable {C D S : SSet.{u}} (g : D ⟶ C) (p : C ⟶ S) (q : D ⟶ S) (w : g ≫ p = q)

private def relativeBaseCoordinate : (totalOver g).left ⟶ C :=
  (pullback.fst (constantToFinal C) (finalPushforward.map (localMap g))).left ≫ fst C I

private abbrev relativeBase : (totalOver g).left ⟶ S := relativeBaseCoordinate g ≫ p

private theorem probe_base {A : Over I} (a : A ⟶ totalOver g) :
    (probeEquiv g A a).base = a.left ≫ relativeBaseCoordinate g := by
  simp only [relativeBaseCoordinate]
  change (a ≫ pullback.fst _ _).left ≫ fst C I = _
  rw [Over.comp_left, Category.assoc]

private theorem extendRelative {A B : Over I} (a : A ⟶ B) (s : A ⟶ totalOver g)
    (b : B.left ⟶ C) (hb : a.left ≫ b = (probeEquiv g A s).base)
    [IsIso (coloredMap a)] :
    ∃ t : B ⟶ totalOver g, a ≫ t = s ∧ t.left ≫ relativeBaseCoordinate g = b := by
  let l := inv (coloredMap a) ≫ (probeEquiv g A s).label
  have hc : (colored B).ι ≫ b = l ≫ g := by
    apply (cancel_epi (coloredMap a)).1
    rw [coloredMap_ι_assoc, hb, (probeEquiv g A s).comm, Category.assoc,
      IsIso.hom_inv_id_assoc]
  let t := (probeEquiv g B).symm ⟨b, l, hc⟩
  have ht : probeEquiv g B t = ⟨b, l, hc⟩ := Equiv.apply_symm_apply _ _
  refine ⟨t, probeEquiv_ext g ?_ ?_, (probe_base g t).symm.trans (congrArg Probe.base ht)⟩
  · rw [probeEquiv_precomp_base, ht]
    exact hb
  · rw [probeEquiv_precomp_label, ht]
    exact IsIso.hom_inv_id_assoc _ _

private def oneLabel {A : Over I} (hA : colored A = ⊤) (s : A ⟶ totalOver g) :
    A.left ⟶ D := (coloredTop hA).inv ≫ (probeEquiv g A s).label

private theorem oneLabel_base {A : Over I} (hA : colored A = ⊤) (s : A ⟶ totalOver g) :
    oneLabel g hA s ≫ g = s.left ≫ relativeBaseCoordinate g := by
  rw [oneLabel, Category.assoc, ← (probeEquiv g A s).comm, ← coloredTop_hom hA,
    Iso.inv_hom_id_assoc, probe_base]

private theorem extendRelativeOne {A B : Over I} (a : A ⟶ B) (s : A ⟶ totalOver g)
    (hA : colored A = ⊤) (l : B.left ⟶ D)
    (hl : a.left ≫ l = oneLabel g hA s) :
    ∃ t : B ⟶ totalOver g, a ≫ t = s ∧ t.left ≫ relativeBaseCoordinate g = l ≫ g ∧
      (∀ hB : colored B = ⊤, oneLabel g hB t = l) := by
  let t := (probeEquiv g B).symm ⟨l ≫ g, (colored B).ι ≫ l, (Category.assoc _ _ _).symm⟩
  have ht : probeEquiv g B t = ⟨l ≫ g, (colored B).ι ≫ l, (Category.assoc _ _ _).symm⟩ :=
    Equiv.apply_symm_apply _ _
  refine ⟨t, probeEquiv_ext g ?_ ?_, (probe_base g t).symm.trans (congrArg Probe.base ht), ?_⟩
  · rw [probeEquiv_precomp_base, ht]
    change a.left ≫ l ≫ g = _
    rw [← Category.assoc, hl, oneLabel_base, probe_base]
  · rw [probeEquiv_precomp_label, ht, coloredMap_ι_assoc, hl, oneLabel,
      ← coloredTop_hom hA, Iso.hom_inv_id_assoc]
  · intro hB
    rw [oneLabel, ht]
    change (coloredTop hB).inv ≫ (colored B).ι ≫ l = l
    rw [← coloredTop_hom hB, Iso.inv_hom_id_assoc]


private def relativeProjection : (totalOver g).left ⟶ S ⊗ I :=
  CartesianMonoidalCategory.lift (relativeBase g p) (totalOver g).hom

private theorem relativeProbe {A B : SSet.{u}} {i : A ⟶ B} {f : A ⟶ (totalOver g).left}
    {b : B ⟶ S ⊗ I} (sq : CommSq f i (relativeProjection g p) b) :
    CommSq f i (totalOver g).hom (b ≫ snd S I) := by
  constructor
  have h := congrArg (· ≫ snd S I) sq.w
  simpa only [Category.assoc, relativeProjection, lift_snd] using h

private theorem relativeProbeBase {A B : SSet.{u}} {i : A ⟶ B}
    {f : A ⟶ (totalOver g).left} {b : B ⟶ S ⊗ I}
    (sq : CommSq f i (relativeProjection g p) b) :
    (probeEquiv g (Over.mk (i ≫ b ≫ snd S I))
      (Over.homMk f (relativeProbe g p sq).w)).base ≫ p =
      i ≫ b ≫ fst S I := by
  have h := congrArg (· ≫ fst S I) sq.w
  simpa only [Category.assoc, relativeProjection, lift_fst, probe_base, Over.homMk_left] using h

private theorem hasLift_relativeProjection {A B : SSet.{u}} {i : A ⟶ B}
    {f : A ⟶ (totalOver g).left} {b : B ⟶ S ⊗ I}
    (sq : CommSq f i (relativeProjection g p) b)
    (h : ∃ t : Over.mk (b ≫ snd S I) ⟶ totalOver g,
      diagramOver i (b ≫ snd S I) ≫ t = Over.homMk f (relativeProbe g p sq).w ∧
      t.left ≫ relativeBase g p = b ≫ fst S I) : sq.HasLift := by
  obtain ⟨t, ht, hb⟩ := h
  refine CommSq.HasLift.mk' ⟨t.left, congrArg Over.Hom.left ht, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, relativeProjection, lift_fst] using hb
  · have htColor : t.left ≫ (totalOver g).hom = b ≫ snd S I := Over.w t
    simpa only [Category.assoc, relativeProjection, lift_snd] using htColor

include w in
private theorem innerFibration_relativeProjection [InnerFibration p] [InnerFibration q] :
    InnerFibration (relativeProjection g p) := by
  constructor
  intro A B i hi
  obtain @⟨n, k, hk, hn⟩ := hi
  constructor
  intro f b sq
  let j := (horn (n + 2) k : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
  let bI := b ≫ snd S I
  let bS := b ≫ fst S I
  let s : Over.mk (j ≫ bI) ⟶ totalOver g := Over.homMk f (relativeProbe g p sq).w
  let a := diagramOver j bI
  apply hasLift_relativeProjection g p sq
  have hbase : (probeEquiv g _ s).base ≫ p = j ≫ bS := relativeProbeBase g p sq
  rcases simplex_zero_or_one bI with h | h
  · let : IsIso (coloredMap a) :=
      coloredMap_isIso_of_le _ bI (colored_simplex_le_horn bI k (ne_of_gt hk) h)
    let baseSq : CommSq (probeEquiv g _ s).base j p bS := ⟨hbase⟩
    obtain ⟨l⟩ := ((mem_innerFibrations p _ (innerHornInclusions.intro k hk hn)).sq_hasLift
      baseSq).exists_lift
    obtain ⟨t, ht, htBase⟩ := extendRelative g a s l.l l.fac_left
    exact ⟨t, ht, by rw [relativeBase, ← Category.assoc, htBase, l.fac_right]⟩
  · have hA : colored (Over.mk (j ≫ bI)) = ⊤ := by
      rw [h]
      change colored (Over.mk (color (Λ[n + 2, k] : SSet.{u}) 1)) = ⊤
      exact colored_one _
    let labelSq : CommSq (oneLabel g hA s) j q bS := ⟨
      (congrArg (oneLabel g hA s ≫ ·) w.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ p) (oneLabel_base g hA s)).trans
            ((congrArg (· ≫ p) (probe_base g s).symm).trans hbase)))⟩
    obtain ⟨l⟩ := ((mem_innerFibrations q _ (innerHornInclusions.intro k hk hn)).sq_hasLift
      labelSq).exists_lift
    obtain ⟨t, ht, htBase, _⟩ := extendRelativeOne g a s hA l.l l.fac_left
    exact ⟨t, ht, by rw [relativeBase, ← Category.assoc, htBase, Category.assoc, w, l.fac_right]⟩

private theorem oneLabel_precomp {A B : Over I} (a : A ⟶ B)
    (hA : colored A = ⊤) (hB : colored B = ⊤) (s : B ⟶ totalOver g) :
    oneLabel g hA (a ≫ s) = a.left ≫ oneLabel g hB s := by
  let : IsIso (colored A).ι := colored_ι_isIso hA
  apply (cancel_epi (colored A).ι).1
  rw [oneLabel, ← coloredTop_hom hA, Iso.hom_inv_id_assoc,
    probeEquiv_precomp_label, oneLabel]
  rw [coloredTop_hom hA, ← coloredMap_ι_assoc, ← coloredTop_hom hB, Iso.hom_inv_id_assoc]

include w in
private theorem isCartesianEdge_relativeProjection {c : I ⟶ I}
    (E : Over.mk c ⟶ totalOver g)
    (hC : IsCartesianEdge p (probeEquiv g (Over.mk c) E).base)
    (hD : ∀ h : colored (Over.mk c) = ⊤, IsCartesianEdge q (oneLabel g h E)) :
    IsCartesianEdge (relativeProjection g p) E.left := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n f b sq hEdge
  let j := (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let bI := b ≫ snd S I
  let bS := b ≫ fst S I
  let s : Over.mk (j ≫ bI) ⟶ totalOver g := Over.homMk f (relativeProbe g p sq).w
  let a := diagramOver j bI
  let e := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  have he : e ≫ (j ≫ bI) = c := by
    change e ≫ (j ≫ b ≫ snd S I) = c
    rw [← (relativeProbe g p sq).w, ← Category.assoc, hEdge]
    exact Over.w E
  let edgeIn : Over.mk c ⟶ Over.mk (j ≫ bI) := Over.homMk e he
  have hs : edgeIn ≫ s = E := by
    apply Over.OverMorphism.ext
    exact hEdge
  apply hasLift_relativeProjection g p sq
  have hbase : (probeEquiv g _ s).base ≫ p = j ≫ bS := relativeProbeBase g p sq
  rcases simplex_zero_or_one bI with h | h
  · have hLast : Fin.last (0 + n + 2) ≠ 0 := by
      intro hz
      have hc := congrArg Fin.val hz
      simp at hc
    let : IsIso (coloredMap a) :=
      coloredMap_isIso_of_le _ bI (colored_simplex_le_horn bI _ hLast h)
    let baseSq : CommSq (probeEquiv g _ s).base j p bS := ⟨hbase⟩
    have hb : e ≫ (probeEquiv g _ s).base = (probeEquiv g _ E).base :=
      ((probeEquiv_precomp_base g edgeIn s).symm).trans
        (congrArg (fun f ↦ (probeEquiv g _ f).base) hs)
    obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 hC n baseSq hb).exists_lift
    obtain ⟨t, ht, htBase⟩ := extendRelative g a s l.l l.fac_left
    exact ⟨t, ht, by rw [relativeBase, ← Category.assoc, htBase, l.fac_right]⟩
  · have hA : colored (Over.mk (j ≫ bI)) = ⊤ := by
      rw [h]
      change colored (Over.mk (color (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) 1)) = ⊤
      exact colored_one _
    have hE : colored (Over.mk c) = ⊤ := by
      rw [← he, h]
      change colored (Over.mk (color I 1)) = ⊤
      exact colored_one _
    let labelSq : CommSq (oneLabel g hA s) j q bS := ⟨
      (congrArg (oneLabel g hA s ≫ ·) w.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ p) (oneLabel_base g hA s)).trans
            ((congrArg (· ≫ p) (probe_base g s).symm).trans hbase)))⟩
    have hb : e ≫ oneLabel g hA s = oneLabel g hE E :=
      (oneLabel_precomp g edgeIn hE hA s).symm.trans (congrArg (oneLabel g hE) hs)
    obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn q _).1 (hD hE) n
      labelSq hb).exists_lift
    obtain ⟨t, ht, htBase, _⟩ := extendRelativeOne g a s hA l.l l.fac_left
    exact ⟨t, ht, by rw [relativeBase, ← Category.assoc, htBase, Category.assoc, w, l.fac_right]⟩

private theorem colored_eq_final : colored (Over.mk (𝟙 I.{u})) = final :=
  Subcomplex.preimage_id _

private theorem coloredMap_isIso_atTarget {c : I.{u} ⟶ I.{u}}
    (hc : c = color I 0 ∨ c = 𝟙 I) :
    IsIso (coloredMap (diagramOver (stdSimplex.δ (0 : Fin 2)) c)) := by
  rcases hc with rfl | rfl
  · have hA : colored (Over.mk (stdSimplex.δ (0 : Fin 2) ≫ color I 0)) = ⊥ :=
      colored_zero Δ[0]
    have hB : colored (Over.mk (color I 0)) = ⊥ := colored_zero I
    exact isIso_of_isInitial (hA.symm ▸ Subcomplex.isInitialBot)
      (hB.symm ▸ Subcomplex.isInitialBot) _
  · have hA : colored (Over.mk (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 I)) = ⊤ := by
      rw [Category.comp_id, stdSimplex.δ_zero_eq_const]
      exact colored_one Δ[0]
    let hT := stdSimplex.isTerminalObj₀.ofIso (coloredTop hA).symm
    have hB : IsTerminal (colored (Over.mk (𝟙 I)) : SSet.{u}) :=
      colored_eq_final.symm ▸ finalTerminal
    exact isIso_of_isTerminal hT hB _

private theorem colored_not_top_atSource {c : I.{u} ⟶ I.{u}}
    (hc : c = color I 0 ∨ c = 𝟙 I) :
    colored (Over.mk c) ≠ ⊤ := by
  intro h
  have hz : (SSet.yonedaEquiv c) 0 = 0 := by
    rcases hc with rfl | rfl
    · rw [← Category.id_comp (color I 0), SSet.yonedaEquiv_comp]
      exact color_apply 0 _ _
    · rfl
  have hi : colored (Over.mk c) ≤ horn 1 1 := colored_simplex_le_horn c 1 (by decide) hz
  rw [h] at hi
  have hv : (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) ∈
      (horn 1 1 : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
    hi _ (by trivial)
  rw [mem_horn_iff_notMem_range] at hv
  rcases hv with ⟨k, hk, hn⟩
  have hk' : k = 0 := by
    fin_cases k
    · rfl
    · contradiction
  subst k
  apply hn
  exact ⟨0, rfl⟩

include w in
private theorem isCartesianFibration_relativeProjection
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hg : ∀ e : I ⟶ D, IsCartesianEdge q e → IsCartesianEdge p (e ≫ g)) :
    IsCartesianFibration (relativeProjection g p) := by
  let : InnerFibration p := hp.1
  let : InnerFibration q := hq.1
  refine ⟨innerFibration_relativeProjection g p q w, ?_⟩
  intro b y hy
  let bI := b ≫ snd S I
  let bS := b ≫ fst S I
  let d := stdSimplex.δ.{u} (0 : Fin 2)
  let v : Over.mk (d ≫ bI) ⟶ totalOver g := Over.homMk y (relativeProbe g p ⟨hy⟩).w
  let a := diagramOver d bI
  have hv : (probeEquiv g _ v).base ≫ p = d ≫ bS :=
    relativeProbeBase g p ⟨hy⟩
  have conclude {t : Over.mk bI ⟶ totalOver g} (ht : a ≫ t = v)
      (htBase : (probeEquiv g _ t).base ≫ p = bS)
      (hC : IsCartesianEdge p (probeEquiv g _ t).base)
      (hD : ∀ h : colored (Over.mk bI) = ⊤, IsCartesianEdge q (oneLabel g h t)) :
      ∃ e : I ⟶ (totalOver g).left, d ≫ e = y ∧ e ≫ relativeProjection g p = b ∧
        IsCartesianEdge (relativeProjection g p) e := by
    refine ⟨t.left, congrArg Over.Hom.left ht, ?_,
      isCartesianEdge_relativeProjection g p q w t hC hD⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, relativeProjection, lift_fst, relativeBase, probe_base] using htBase
    · have hColor : t.left ≫ (totalOver g).hom = bI := Over.w t
      simpa only [Category.assoc, relativeProjection, lift_snd] using hColor
  by_cases h : bI = color I 1
  swap
  · have hc : bI = color I 0 ∨ bI = 𝟙 I :=
      (intervalEdge_cases bI).elim Or.inl (fun ht ↦ Or.inr (ht.resolve_right h))
    let : IsIso (coloredMap a) := coloredMap_isIso_atTarget hc
    obtain ⟨e, he, heBase, heCart⟩ := hp.2 bS (probeEquiv g _ v).base hv
    obtain ⟨t, ht, htBase⟩ := extendRelative g a v e he
    rw [← probe_base] at htBase
    exact conclude ht (htBase.symm ▸ heBase) (htBase.symm ▸ heCart)
      (fun hn ↦ (colored_not_top_atSource hc hn).elim)
  · have hV : colored (Over.mk (d ≫ bI)) = ⊤ := by
      rw [h]
      exact colored_one Δ[0]
    have hI : colored (Over.mk bI) = ⊤ := h.symm ▸ colored_one I
    have hvLabel : oneLabel g hV v ≫ q = d ≫ bS :=
      (congrArg (oneLabel g hV v ≫ ·) w.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ p) (oneLabel_base g hV v)).trans
            ((congrArg (· ≫ p) (probe_base g v).symm).trans hv)))
    obtain ⟨e, he, heBase, heCart⟩ := hq.2 bS (oneLabel g hV v) hvLabel
    obtain ⟨t, ht, htBase, htLabel⟩ := extendRelativeOne g a v hV e he
    rw [← probe_base] at htBase
    exact conclude ht (by rw [htBase, Category.assoc, w, heBase])
      (htBase.symm ▸ hg e heCart) (fun h ↦ (htLabel h).symm ▸ heCart)

example (S : SSet.{u}) :
    IsCartesianFibration (relativeProjection (𝟙 S) (𝟙 S)) :=
  isCartesianFibration_relativeProjection (𝟙 S) (𝟙 S) (𝟙 S) (Category.id_comp _)
    (isCartesianFibration_of_isIso _) (isCartesianFibration_of_isIso _)
    (fun e _ ↦ isCartesianEdge_of_isIso (𝟙 S) (e ≫ 𝟙 S))


section BaseChange

variable {T : SSet.{u}} (k : T ⟶ S)

private def baseChangedMap (w : g ≫ p = q) : pullback q k ⟶ pullback p k :=
  pullback.lift (pullback.fst q k ≫ g) (pullback.snd q k)
    (by rw [Category.assoc, w, pullback.condition])

private abbrev totalOverBaseChange : Over I :=
  Over.mk (pullback.fst (relativeBase g p) k ≫ (totalOver g).hom)

private def fromBaseChangeOver {A : Over I} (a : A ⟶ totalOverBaseChange g p k) :
    A ⟶ totalOver g :=
  Over.homMk (a.left ≫ pullback.fst _ _) (by
    rw [Category.assoc]
    exact Over.w a)

private theorem fromBaseChangeOver_comp {A B : Over I} (a : A ⟶ B)
    (b : B ⟶ totalOverBaseChange g p k) :
    fromBaseChangeOver g p k (a ≫ b) = a ≫ fromBaseChangeOver g p k b := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

private def pullbackProbe {A : Over I} (a : A ⟶ totalOverBaseChange g p k) :
    Probe (baseChangedMap g p q k w) A where
  base :=
    pullback.lift ((probeEquiv g A (fromBaseChangeOver g p k a)).base)
      (a.left ≫ pullback.snd _ _) (by
        rw [probe_base]
        change ((a.left ≫ pullback.fst _ _) ≫ relativeBaseCoordinate g) ≫ p =
          (a.left ≫ pullback.snd _ _) ≫ k
        simpa only [Category.assoc, relativeBase] using
          congrArg (a.left ≫ ·) (pullback.condition (f := relativeBase g p) (g := k)))
  label :=
    pullback.lift ((probeEquiv g A (fromBaseChangeOver g p k a)).label)
      ((colored A).ι ≫ a.left ≫ pullback.snd _ _) (by
        rw [← w, ← Category.assoc, ← (probeEquiv g A (fromBaseChangeOver g p k a)).comm,
          probe_base]
        change ((colored A).ι ≫ (a.left ≫ pullback.fst _ _) ≫ relativeBaseCoordinate g) ≫ p =
          ((colored A).ι ≫ a.left ≫ pullback.snd _ _) ≫ k
        simpa only [Category.assoc, relativeBase] using
          congrArg ((colored A).ι ≫ a.left ≫ ·)
            (pullback.condition (f := relativeBase g p) (g := k)))
  comm := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, baseChangedMap]
      rw [pullback.lift_fst_assoc]
      exact (probeEquiv g A (fromBaseChangeOver g p k a)).comm
    · simp only [Category.assoc, pullback.lift_snd, baseChangedMap]

private def forgetBaseChangeProbe {A : Over I} (z : Probe (baseChangedMap g p q k w) A) :
    Probe g A where
  base := z.base ≫ pullback.fst _ _
  label := z.label ≫ pullback.fst _ _
  comm := by
    have h := congrArg (· ≫ pullback.fst p k) z.comm
    simpa only [Category.assoc, baseChangedMap, pullback.lift_fst] using h

private theorem forgetBaseChangeProbe_time {A : Over I}
    (z : Probe (baseChangedMap g p q k w) A) :
    z.label ≫ pullback.snd q k = (colored A).ι ≫ z.base ≫ pullback.snd p k := by
  have h := congrArg (· ≫ pullback.snd p k) z.comm
  simpa only [Category.assoc, baseChangedMap, pullback.lift_snd] using h.symm

private def fromPullbackProbe {A : Over I} (z : Probe (baseChangedMap g p q k w) A) :
    A ⟶ totalOverBaseChange g p k := by
  let a := (probeEquiv g A).symm (forgetBaseChangeProbe g p q w k z)
  have h : probeEquiv g A a = forgetBaseChangeProbe g p q w k z := Equiv.apply_symm_apply _ _
  have hc : a.left ≫ relativeBase g p = (z.base ≫ pullback.snd p k) ≫ k := by
    rw [relativeBase, ← Category.assoc, ← probe_base g a, h, forgetBaseChangeProbe]
    simp only [Category.assoc, pullback.condition]
  refine Over.homMk (pullback.lift a.left (z.base ≫ pullback.snd _ _) hc) ?_
  change pullback.lift a.left (z.base ≫ pullback.snd _ _) hc ≫
    pullback.fst _ _ ≫ (totalOver g).hom = A.hom
  rw [pullback.lift_fst_assoc, Over.w]

private theorem fromPullbackProbe_forget {A : Over I}
    (z : Probe (baseChangedMap g p q k w) A) :
    probeEquiv g A (fromBaseChangeOver g p k (fromPullbackProbe g p q w k z)) =
      forgetBaseChangeProbe g p q w k z := by
  rw [show fromBaseChangeOver g p k (fromPullbackProbe g p q w k z) =
    (probeEquiv g A).symm (forgetBaseChangeProbe g p q w k z) from
      Over.OverMorphism.ext (pullback.lift_fst _ _ _)]
  exact Equiv.apply_symm_apply _ _

private def baseChangeProbeEquiv (A : Over I) :
    (A ⟶ totalOverBaseChange g p k) ≃ Probe (baseChangedMap g p q k w) A where
  toFun := pullbackProbe g p q w k
  invFun := fromPullbackProbe g p q w k
  left_inv a := by
    have h : forgetBaseChangeProbe g p q w k (pullbackProbe g p q w k a) =
        probeEquiv g A (fromBaseChangeOver g p k a) := by
      apply Probe.ext <;> exact pullback.lift_fst _ _ _
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = a.left ≫ pullback.fst _ _
      rw [pullback.lift_fst, h, Equiv.symm_apply_apply]
      rfl
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = a.left ≫ pullback.snd _ _
      rw [pullback.lift_snd]
      exact pullback.lift_snd _ _ _
  right_inv z := by
    apply Probe.ext
    · apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst, fromPullbackProbe_forget]
        rfl
      · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
        rw [pullback.lift_snd]
        exact pullback.lift_snd _ _ _
    · apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst, fromPullbackProbe_forget]
        rfl
      · change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
        have hlt : (fromPullbackProbe g p q w k z).left ≫ pullback.snd _ _ =
            z.base ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
        rw [pullback.lift_snd, hlt]
        exact (forgetBaseChangeProbe_time g p q w k z).symm

private theorem baseChangeProbeEquiv_precomp {A B : Over I} (a : A ⟶ B)
    (b : B ⟶ totalOverBaseChange g p k) :
    (probeEquiv (baseChangedMap g p q k w) A).symm (baseChangeProbeEquiv g p q w k A (a ≫ b)) =
      a ≫ (probeEquiv (baseChangedMap g p q k w) B).symm (baseChangeProbeEquiv g p q w k B b) := by
  apply (probeEquiv (baseChangedMap g p q k w) A).injective
  rw [Equiv.apply_symm_apply]
  apply Probe.ext
  · rw [probeEquiv_precomp_base, Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · simp only [baseChangeProbeEquiv, Equiv.coe_fn_mk, pullbackProbe, pullback.lift_fst,
        Category.assoc, fromBaseChangeOver_comp, probeEquiv_precomp_base]
    · simp only [baseChangeProbeEquiv, Equiv.coe_fn_mk, pullbackProbe, pullback.lift_snd,
        Over.comp_left, Category.assoc]
  · rw [probeEquiv_precomp_label, Equiv.apply_symm_apply]
    apply pullback.hom_ext
    · simp only [baseChangeProbeEquiv, Equiv.coe_fn_mk, pullbackProbe, pullback.lift_fst,
        Category.assoc, fromBaseChangeOver_comp, probeEquiv_precomp_label]
    · simp only [baseChangeProbeEquiv, Equiv.coe_fn_mk, pullbackProbe, pullback.lift_snd,
        Over.comp_left, Category.assoc, coloredMap_ι_assoc]

include w in
private def totalOverBaseChangeIso : totalOverBaseChange g p k ≅
    totalOver (baseChangedMap g p q k w) := by
  let h (A : Over I) :=
    (baseChangeProbeEquiv g p q w k A).trans (probeEquiv (baseChangedMap g p q k w) A).symm
  have nat {A B : Over I} (a : A ⟶ B) (b : B ⟶ totalOverBaseChange g p k) :
      h A (a ≫ b) = a ≫ h B b := baseChangeProbeEquiv_precomp g p q w k a b
  let f := h _ (𝟙 _)
  let i := (h _).symm (𝟙 (totalOver (baseChangedMap g p q k w)))
  have hi : h _ i = 𝟙 _ := Equiv.apply_symm_apply _ _
  refine ⟨f, i, ?_, ?_⟩
  · apply (h _).injective
    rw [nat, hi, Category.comp_id]
  · rw [← nat i (𝟙 _), Category.comp_id, hi]

private theorem totalOverBaseChangeIso_probe {A : Over I}
    (a : A ⟶ totalOverBaseChange g p k) :
    probeEquiv (baseChangedMap g p q k w) A (a ≫ (totalOverBaseChangeIso g p q w k).hom) =
      pullbackProbe g p q w k a := by
  have h := baseChangeProbeEquiv_precomp g p q w k a (𝟙 _)
  rw [Category.comp_id] at h
  change (probeEquiv (baseChangedMap g p q k w) A).symm (pullbackProbe g p q w k a) =
    a ≫ (totalOverBaseChangeIso g p q w k).hom at h
  rw [← h, Equiv.apply_symm_apply]

private theorem totalOverBaseChangeIso_hom_coordinate :
    (totalOverBaseChangeIso g p q w k).hom.left ≫
      relativeBaseCoordinate (baseChangedMap g p q k w) ≫ pullback.snd p k =
        pullback.snd (relativeBase g p) k := by
  have h := totalOverBaseChangeIso_probe g p q w k (𝟙 _)
  rw [Category.id_comp] at h
  rw [← Category.assoc, ← probe_base, congrArg Probe.base h]
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  rw [pullback.lift_snd]
  exact Category.id_comp _


end BaseChange

end

end HigherToposTheory.CartesianIntervalCorrespondence

end

section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace CartesianIntervalCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false


variable {C D S : SSet.{u}} (g : D ⟶ C) (p : C ⟶ S) (q : D ⟶ S) (w : g ≫ p = q)

private abbrev sliceArrow : Over.mk q ⟶ Over.mk p := Over.homMk g w

private theorem intervalFace_zero (K : SSet.{u}) :
    IntervalCorrespondence.intervalFace K 0 = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.ι₀]

private theorem intervalFace_one (K : SSet.{u}) :
    IntervalCorrespondence.intervalFace K 1 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.ι₁]

private def cylinderComparison : SimplicialSliceMappingCylinder.carrier (sliceArrow g p q w) ⟶
    (totalOver g).left :=
  (SimplicialSliceMappingCylinder.isPushout_obj (sliceArrow g p q w)).desc
    (cylinderOver g).left (sourceOver g).left (by
      change SSet.ι₀ ≫ (cylinderOver g).left = g ≫ (sourceOver g).left
      rw [← intervalFace_zero]
      exact congrArg Over.Hom.left (cylinderOver_atSource g))

@[reassoc]
private theorem cylinderComparison_prism :
    (SimplicialSliceMappingCylinder.prismIn (sliceArrow g p q w)).left ≫ cylinderComparison g p q w =
      (cylinderOver g).left :=
  (SimplicialSliceMappingCylinder.isPushout_obj (sliceArrow g p q w)).inl_desc _ _ _

@[reassoc]
private theorem cylinderComparison_target :
    (SimplicialSliceMappingCylinder.targetIn (sliceArrow g p q w)).left ≫ cylinderComparison g p q w =
      (sourceOver g).left :=
  (SimplicialSliceMappingCylinder.isPushout_obj (sliceArrow g p q w)).inr_desc _ _ _

private theorem cylinderComparison_overBase :
    cylinderComparison g p q w ≫ relativeBase g p =
      (SimplicialSliceMappingCylinder.obj (sliceArrow g p q w)).hom := by
  apply (SimplicialSliceMappingCylinder.isPushout_obj (sliceArrow g p q w)).hom_ext
  · rw [← Category.assoc, cylinderComparison_prism, relativeBase, ← Category.assoc,
      ← probe_base, cylinderOver_base, Category.assoc, w]
    exact (Over.w (SimplicialSliceMappingCylinder.prismIn (sliceArrow g p q w))).symm
  · rw [← Category.assoc, cylinderComparison_target, relativeBase, ← Category.assoc,
      ← probe_base, probeEquiv_sourceOver]
    change (𝟙 C) ≫ p = _
    rw [Category.id_comp]
    exact (Over.w (SimplicialSliceMappingCylinder.targetIn (sliceArrow g p q w))).symm

private theorem opposite_prism_zero (X : SSet.{u}) :
    SSet.opFunctor.map (SSet.ι₀ : X ⟶ X ⊗ I) ≫
      (LeftExtensionCylinder.oppositePrismIso X).hom = SSet.ι₁ := by
  rw [← intervalFace_zero, opPrismIso_face X (0 : Fin 2)]
  exact intervalFace_one X.op

private theorem opposite_isPushout : IsPushout (SSet.ι₁ : D.op ⟶ D.op ⊗ I)
    (SSet.opFunctor.map g)
    ((LeftExtensionCylinder.oppositePrismIso D).inv ≫ SSet.opFunctor.map
      (SimplicialSliceMappingCylinder.prismIn (sliceArrow g p q w)).left)
    (SSet.opFunctor.map (SimplicialSliceMappingCylinder.targetIn (sliceArrow g p q w)).left) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  apply (((SimplicialSliceMappingCylinder.isPushout_obj (sliceArrow g p q w)).map
    SSet.opFunctor)).of_iso (Iso.refl _) (LeftExtensionCylinder.oppositePrismIso D) (Iso.refl _)
      (Iso.refl _)
  · change SSet.opFunctor.map (SSet.ι₀ : D ⟶ D ⊗ I) ≫
      (LeftExtensionCylinder.oppositePrismIso D).hom = SSet.ι₁ ≫ 𝟙 _
    rw [Category.comp_id, opposite_prism_zero]
  · simp
  · simp
  · simp

private def oppositeCylinder : (oppositeCorrespondence (correspondence g)).Cylinder
    (oppositeCorrespondence (correspondence g)).sourceInclusion
    (SSet.opFunctor.map g ≫ (oppositeCorrespondence (correspondence g)).targetInclusion) where
  hom := (LeftExtensionCylinder.oppositePrismIso D).inv ≫ SSet.opFunctor.map (cylinderOver g).left
  over := by
    change _ ≫ (SSet.opFunctor.map (totalOver g).hom ≫ _) = _
    rw [Category.assoc, ← SSet.opFunctor.map_comp_assoc, Over.w (cylinderOver g)]
    change (LeftExtensionCylinder.oppositePrismIso D).inv ≫
      SSet.opFunctor.map (snd D I) ≫ (stdSimplex.opIso ⦋1⦌).hom = _
    rw [← opPrismIso_snd, Iso.inv_hom_id_assoc]
  atSource := by
    have hi := opPrismIso_face D (1 : Fin 2)
    change _ = IntervalCorrespondence.intervalFace D.op 0 at hi
    rw [← hi]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← SSet.opFunctor.map_comp,
      oppositeCorrespondence_source]
    exact congrArg SSet.opFunctor.map (associatedRightCylinder g).atTarget
  atTarget := by
    have hi := opPrismIso_face D (0 : Fin 2)
    change _ = IntervalCorrespondence.intervalFace D.op 1 at hi
    rw [← hi]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← SSet.opFunctor.map_comp,
      oppositeCorrespondence_target]
    exact congrArg SSet.opFunctor.map (associatedRightCylinder g).atSource

private theorem oppositeCylinder_cocartesian [C.Quasicategory] (y : D.op _⦋0⦌) :
    IsCocartesianEdge (oppositeCorrespondence (correspondence g)).projection
      (IntervalCorrespondence.intervalEdge y ≫ (oppositeCylinder g).hom) := by
  open LeanFormalizations.Quasicategories in
  let x : D _⦋0⦌ := SSet.opObjEquiv y
  have he : y = SSet.opObjEquiv.symm x := (Equiv.symm_apply_apply _ _).symm
  change IsCocartesianEdge (oppositeIntervalProjection (correspondence g).projection)
    (IntervalCorrespondence.intervalEdge y ≫ (LeftExtensionCylinder.oppositePrismIso D).inv ≫
      SSet.opFunctor.map (cylinderOver g).left)
  rw [he, ← opPrismIso_edge x]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have h := (HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op
    (correspondence g).projection _).1 (associatedRightCylinder_edge_isCartesian g x)
  rw [isCocartesianEdge_iff_shared] at h ⊢
  exact isCocartesianEdge_comp _ _ _ h
    (isCocartesianEdge_of_leftFibrations _ (rlp_of_isIso _ _) _)

private theorem categoricalEquivalences_cylinderComparison [C.Quasicategory] [D.Quasicategory] :
    categoricalEquivalences (cylinderComparison g p q w) := by
  let M := oppositeCorrespondence (correspondence g)
  obtain ⟨j, hj, _, hPrism, hTarget⟩ := M.exists_categoricalCylinderComparison
    (oppositeCorrespondence_cocartesian (correspondence g) (isCartesianFibration_correspondence g))
    (oppositeCylinder g) (oppositeCylinder_cocartesian g)
  let square := opposite_isPushout g p q w
  let e := square.isoIsPushout _ _ (LeftExtensionCylinder.isPushout (SSet.opFunctor.map g))
  have hMap : SSet.opFunctor.map (cylinderComparison g p q w) = e.hom ≫ j := by
    apply square.hom_ext
    · rw [Category.assoc, ← SSet.opFunctor.map_comp, cylinderComparison_prism,
        ← Category.assoc, IsPushout.inl_isoIsPushout_hom, hPrism]
      rfl
    · rw [← SSet.opFunctor.map_comp, cylinderComparison_target,
        ← Category.assoc, IsPushout.inr_isoIsPushout_hom, hTarget,
        oppositeCorrespondence_target]
      rfl
  apply (categoricalEquivalences_op_iff _).1
  exact hMap.symm ▸ categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hj


end

end CartesianIntervalCorrespondence
end HigherToposTheory

end

section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianIntervalCorrespondence

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev Interval := (Δ[1] : SSet.{u})

variable {C D S T : SSet.{u}} (g : D ⟶ C) (p : C ⟶ S) (q : D ⟶ S) (w : g ≫ p = q)
    (k : T ⟶ S)

private abbrev gT := baseChangedMap g p q k w

private theorem gT_over : gT g p q w k ≫ pullback.snd p k = pullback.snd q k :=
  pullback.lift_snd _ _ _

private abbrev totalToPullback := (totalOverBaseChangeIso g p q w k).inv

private theorem totalToPullback_probe {A : Over Interval} (a : A ⟶ totalOver (gT g p q w k)) :
    probeEquiv g A (fromBaseChangeOver g p k (a ≫ totalToPullback g p q w k)) =
      forgetBaseChangeProbe g p q w k (probeEquiv (gT g p q w k) A a) := by
  have he : (a ≫ totalToPullback g p q w k) ≫ (totalOverBaseChangeIso g p q w k).hom = a := by
    simp [totalToPullback, Category.assoc]
  have h := totalOverBaseChangeIso_probe g p q w k (a ≫ totalToPullback g p q w k)
  rw [he] at h
  rw [h]
  apply Probe.ext <;> exact (pullback.lift_fst _ _ _).symm

private theorem totalToPullback_snd {A : Over Interval} (a : A ⟶ totalOver (gT g p q w k)) :
    (a ≫ totalToPullback g p q w k).left ≫ pullback.snd (relativeBase g p) k =
      (probeEquiv (gT g p q w k) A a).base ≫ pullback.snd p k := by
  change (a.left ≫ (totalToPullback g p q w k).left) ≫ pullback.snd (relativeBase g p) k = _
  let e := totalOverBaseChangeIso g p q w k
  have hi : (totalToPullback g p q w k).left ≫ e.hom.left = 𝟙 _ :=
    congrArg Over.Hom.left e.inv_hom_id
  rw [← totalOverBaseChangeIso_hom_coordinate g p q w k, Category.assoc,
    reassoc_of% hi, ← reassoc_of% (probe_base (gT g p q w k) a)]

private theorem totalToPullback_prism_fst :
    ((cylinderOver (gT g p q w k)).left ≫ (totalToPullback g p q w k).left) ≫
      pullback.fst (relativeBase g p) k = (pullback.fst q k ▷ Interval) ≫ (cylinderOver g).left := by
  let a : prism (pullback q k) ⟶ prism D :=
    Over.homMk (pullback.fst q k ▷ Interval) (CartesianMonoidalCategory.whiskerRight_snd _ _)
  have h : fromBaseChangeOver g p k (cylinderOver (gT g p q w k) ≫ totalToPullback g p q w k) =
      a ≫ cylinderOver g := by
    rw [← (probeEquiv g _).injective.eq_iff, totalToPullback_probe]
    apply Probe.ext
    · rw [probeEquiv_precomp_base, cylinderOver_base]
      change (probeEquiv (gT g p q w k) _ (cylinderOver (gT g p q w k))).base ≫
        pullback.fst p k = (pullback.fst q k ▷ Interval) ≫ fst D Interval ≫ g
      have hG : gT g p q w k ≫ pullback.fst p k = pullback.fst q k ≫ g :=
        pullback.lift_fst _ _ _
      rw [cylinderOver_base, Category.assoc, hG,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
    · rw [probeEquiv_precomp_label, cylinderOver_label]
      change (probeEquiv (gT g p q w k) _ (cylinderOver (gT g p q w k))).label ≫
        pullback.fst q k = coloredMap a ≫ (colored (prism D)).ι ≫ fst D Interval
      rw [cylinderOver_label, Category.assoc, coloredMap_ι_assoc]
      change _ = (colored (prism (pullback q k))).ι ≫ (pullback.fst q k ▷ Interval) ≫ fst D Interval
      rw [CartesianMonoidalCategory.whiskerRight_fst]
  exact congrArg Over.Hom.left h

private theorem totalToPullback_target_fst :
    ((sourceOver (gT g p q w k)).left ≫ (totalToPullback g p q w k).left) ≫
      pullback.fst (relativeBase g p) k = pullback.fst p k ≫ (sourceOver g).left := by
  let a := constantProbeMap (pullback.fst p k) 0
  have h : fromBaseChangeOver g p k (sourceOver (gT g p q w k) ≫ totalToPullback g p q w k) =
      a ≫ sourceOver g := by
    rw [← (probeEquiv g _).injective.eq_iff, totalToPullback_probe]
    apply Probe.ext
    · rw [probeEquiv_precomp_base, probeEquiv_sourceOver, forgetBaseChangeProbe,
        probeEquiv_sourceOver]
      change (𝟙 (pullback p k)) ≫ pullback.fst p k = pullback.fst p k ≫ 𝟙 C
      simp
    · exact ((colored_zero (pullback p k)).symm ▸ Subcomplex.isInitialBot).hom_ext _ _
  exact congrArg Over.Hom.left h

private abbrev cylinderOverBase : Over.mk (SimplicialSliceMappingCylinder.obj (sliceArrow g p q w)).hom ⟶
    Over.mk (relativeBase g p) := Over.homMk (cylinderComparison g p q w) (cylinderComparison_overBase g p q w)

@[reassoc]
private theorem pullbackMap_fst {A B : Over S} (f : A ⟶ B) :
    ((Over.pullback k).map f).left ≫ pullback.fst B.hom k = pullback.fst A.hom k ≫ f.left :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem pullbackMap_snd {A B : Over S} (f : A ⟶ B) :
    ((Over.pullback k).map f).left ≫ pullback.snd B.hom k = pullback.snd A.hom k :=
  pullback.lift_snd _ _ _

@[reassoc]
private theorem tensorIso_fst {X : SSet.{u}} (x : X ⟶ S) :
    (SimplicialSliceBaseChange.pullbackTensorIso k x Interval).hom ≫ pullback.fst _ _ =
      pullback.fst x k ▷ Interval :=
  pullback.lift_fst _ _ _

private theorem tensorIso_snd {X : SSet.{u}} (x : X ⟶ S) :
    (SimplicialSliceBaseChange.pullbackTensorIso k x Interval).hom ≫ pullback.snd _ _ =
      fst _ _ ≫ pullback.snd x k :=
  pullback.lift_snd _ _ _

private theorem cylinderComparison_baseChange :
    cylinderComparison (gT g p q w k) (pullback.snd p k) (pullback.snd q k) (gT_over g p q w k) ≫
        (totalToPullback g p q w k).left =
      (SimplicialSliceMappingCylinder.baseChangeIso k (sliceArrow g p q w)).hom ≫
        ((Over.pullback k).map (cylinderOverBase g p q w)).left := by
  let f := (Over.pullback k).map (sliceArrow g p q w)
  have hJf : ((Over.pullback k).map (cylinderOverBase g p q w)).left ≫
      pullback.fst (relativeBase g p) k =
      pullback.fst (SimplicialSliceMappingCylinder.obj (sliceArrow g p q w)).hom k ≫
        cylinderComparison g p q w := pullbackMap_fst k _
  have hJs : ((Over.pullback k).map (cylinderOverBase g p q w)).left ≫
      pullback.snd (relativeBase g p) k =
      pullback.snd (SimplicialSliceMappingCylinder.obj (sliceArrow g p q w)).hom k :=
    pullbackMap_snd k _
  apply (SimplicialSliceMappingCylinder.isPushout_obj f).hom_ext
  · have h := SimplicialSliceMappingCylinder.baseChangeIso_prismIn k (sliceArrow g p q w)
    have hPrism : (SimplicialSliceMappingCylinder.prismIn f).left ≫
        cylinderComparison (gT g p q w k) (pullback.snd p k) (pullback.snd q k)
          (gT_over g p q w k) = (cylinderOver (gT g p q w k)).left :=
      cylinderComparison_prism _ _ _ _
    rw [← Category.assoc, hPrism, reassoc_of% h]
    apply pullback.hom_ext
    · rw [totalToPullback_prism_fst]
      rw [Category.assoc, Category.assoc, hJf,
        pullbackMap_fst_assoc k (SimplicialSliceMappingCylinder.prismIn (sliceArrow g p q w))]
      change _ = (SimplicialSliceBaseChange.pullbackTensorIso k q Interval).hom ≫
        pullback.fst _ _ ≫ _ ≫ cylinderComparison g p q w
      rw [cylinderComparison_prism, tensorIso_fst_assoc]
    · change (cylinderOver (gT g p q w k) ≫ totalToPullback g p q w k).left ≫
        pullback.snd (relativeBase g p) k = _
      rw [totalToPullback_snd, cylinderOver_base, Category.assoc, gT_over]
      rw [Category.assoc, Category.assoc, hJs,
        pullbackMap_snd k (SimplicialSliceMappingCylinder.prismIn (sliceArrow g p q w))]
      exact (tensorIso_snd k q).symm
  · have h := SimplicialSliceMappingCylinder.baseChangeIso_targetIn k (sliceArrow g p q w)
    have hTarget : (SimplicialSliceMappingCylinder.targetIn f).left ≫
        cylinderComparison (gT g p q w k) (pullback.snd p k) (pullback.snd q k)
          (gT_over g p q w k) = (sourceOver (gT g p q w k)).left :=
      cylinderComparison_target _ _ _ _
    rw [← Category.assoc, hTarget, reassoc_of% h]
    apply pullback.hom_ext
    · rw [totalToPullback_target_fst]
      rw [Category.assoc, hJf,
        pullbackMap_fst_assoc k (SimplicialSliceMappingCylinder.targetIn (sliceArrow g p q w))]
      change _ = pullback.fst _ _ ≫ _ ≫ cylinderComparison g p q w
      rw [cylinderComparison_target]
    · change (sourceOver (gT g p q w k) ≫ totalToPullback g p q w k).left ≫
        pullback.snd (relativeBase g p) k = _
      rw [totalToPullback_snd, probeEquiv_sourceOver]
      change 𝟙 _ ≫ pullback.snd p k = _
      rw [Category.id_comp, Category.assoc, hJs,
        pullbackMap_snd k (SimplicialSliceMappingCylinder.targetIn (sliceArrow g p q w))]
      rfl

private theorem categoricalEquivalences_cylinderComparison_baseChange [T.Quasicategory]
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    categoricalEquivalences (((Over.pullback k).map (cylinderOverBase g p q w)).left) := by
  let : InnerFibration (pullback.snd p k) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p k) hp).1
  let : InnerFibration (pullback.snd q k) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q k) hq).1
  let : (pullback p k).Quasicategory := quasicategory_of_innerFibration (pullback.snd p k)
  let : (pullback q k).Quasicategory := quasicategory_of_innerFibration (pullback.snd q k)
  have h := categoricalEquivalences_cylinderComparison
    (gT g p q w k) (pullback.snd p k) (pullback.snd q k) (gT_over g p q w k)
  apply categoricalEquivalences.of_precomp
    (SimplicialSliceMappingCylinder.baseChangeIso k (sliceArrow g p q w)).hom _
    (categoricalEquivalences.of_isIso _)
  rw [← cylinderComparison_baseChange]
  exact categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _)


end
end HigherToposTheory.CartesianIntervalCorrespondence

end

section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianIntervalCorrespondence

private theorem categoricalEquivalences_cylinderComparison_anyBase
    {C D S : SSet.{u}} {g : D ⟶ C} {p : C ⟶ S} {q : D ⟶ S} (w : g ≫ p = q)
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    categoricalEquivalences (cylinderComparison g p q w) := by
  apply categoricalEquivalences_of_simplexPullback (cylinderOverBase g p q w)
  intro n σ
  let : (Δ[n] : SSet.{u}).Quasicategory := quasicategory_stdSimplex n
  exact categoricalEquivalences_cylinderComparison_baseChange g p q w σ hp hq


end HigherToposTheory.CartesianIntervalCorrespondence

end

section

open CategoryTheory Limits MorphismProperty Opposite CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial
universe u
namespace HigherToposTheory.CartesianIntervalCorrespondence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

@[reassoc] private theorem oppositePrism_natural {X Y : SSet.{u}} (a : X ⟶ Y) :
    SSet.opFunctor.map (a ▷ Interval) ≫ (LeftExtensionCylinder.oppositePrismIso Y).hom =
      (LeftExtensionCylinder.oppositePrismIso X).hom ≫ (SSet.opFunctor.map a ▷ Interval) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, opPrismIso_fst, ← SSet.opFunctor.map_comp,
      whiskerRight_fst, SSet.opFunctor.map_comp, Category.assoc, whiskerRight_fst,
      ← Category.assoc, opPrismIso_fst]
  · rw [Category.assoc, opPrismIso_snd, ← SSet.opFunctor.map_comp_assoc,
      whiskerRight_snd, Category.assoc, whiskerRight_snd, opPrismIso_snd]

private def rightCylinderMap {U V : SSet.{u}} {A B : Over U} {A' B' : Over V}
    (f : A ⟶ B) (f' : A' ⟶ B') (a : A.left ⟶ A'.left) (b : B.left ⟶ B'.left)
    (h : f.left ≫ b = a ≫ f'.left) :
    SimplicialSliceMappingCylinder.carrier f ⟶ SimplicialSliceMappingCylinder.carrier f' :=
  pushout.map _ _ _ _ (a ▷ Interval) b a (SSet.ι₀_comp a) h

@[reassoc] private theorem rightCylinderMap_prism {U V : SSet.{u}} {A B : Over U} {A' B' : Over V}
    (f : A ⟶ B) (f' : A' ⟶ B') (a : A.left ⟶ A'.left) (b : B.left ⟶ B'.left)
    (h : f.left ≫ b = a ≫ f'.left) :
    (SimplicialSliceMappingCylinder.prismIn f).left ≫ rightCylinderMap f f' a b h =
      (a ▷ Interval) ≫ (SimplicialSliceMappingCylinder.prismIn f').left := by
  simp only [rightCylinderMap, pushout.map, SimplicialSliceMappingCylinder.prismIn,
    Over.homMk_left, pushout.inl_desc]

@[reassoc] private theorem rightCylinderMap_target {U V : SSet.{u}} {A B : Over U} {A' B' : Over V}
    (f : A ⟶ B) (f' : A' ⟶ B') (a : A.left ⟶ A'.left) (b : B.left ⟶ B'.left)
    (h : f.left ≫ b = a ≫ f'.left) :
    (SimplicialSliceMappingCylinder.targetIn f).left ≫ rightCylinderMap f f' a b h =
      b ≫ (SimplicialSliceMappingCylinder.targetIn f').left := by
  simp only [rightCylinderMap, pushout.map, SimplicialSliceMappingCylinder.targetIn,
    Over.homMk_left, pushout.inr_desc]

private theorem categoricalEquivalences_rightCylinderMap
    {U V : SSet.{u}} {A B : Over U} {A' B' : Over V} (f : A ⟶ B) (f' : A' ⟶ B')
    (a : A.left ⟶ A'.left) (b : B.left ⟶ B'.left) (h : f.left ≫ b = a ≫ f'.left)
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b) :
    categoricalEquivalences (rightCylinderMap f f' a b h) := by
  let : Mono (SimplicialSliceMappingCylinder.zeroOver A).left :=
    mono_of_mono_fac (SSet.ι₀_fst A.left)
  let : Mono (SimplicialSliceMappingCylinder.zeroOver A').left :=
    mono_of_mono_fac (SSet.ι₀_fst A'.left)
  exact categoricalEquivalences_pushout_map_of_mono_left
    (SimplicialSliceMappingCylinder.zeroOver A).left f.left
    (SimplicialSliceMappingCylinder.zeroOver A').left f'.left a (a ▷ Interval) b
    (SSet.ι₀_comp a) h ha (ha.whiskerRight _) hb

variable {C D S T : SSet.{u}} (g : D ⟶ C) (p : C ⟶ S) (q : D ⟶ S) (w : g ≫ p = q)
  (k : T ⟶ S)

private abbrev pulledArrow := (Over.pullback k).map (sliceArrow g p q w)

private def rightCylinderToRelativeFiber : SimplicialSliceMappingCylinder.carrier (pulledArrow g p q w k) ⟶
    pullback (relativeBase g p) k :=
  (SimplicialSliceMappingCylinder.baseChangeIso k (sliceArrow g p q w)).hom ≫
    ((Over.pullback k).map (cylinderOverBase g p q w)).left

private theorem categoricalEquivalences_rightCylinderToRelativeFiber [T.Quasicategory]
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q) :
    categoricalEquivalences (rightCylinderToRelativeFiber g p q w k) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_cylinderComparison_baseChange g p q w k hp hq)

@[reassoc] private theorem rightCylinderToRelativeFiber_prism :
    (SimplicialSliceMappingCylinder.prismIn (pulledArrow g p q w k)).left ≫
      rightCylinderToRelativeFiber g p q w k ≫ pullback.fst (relativeBase g p) k =
        (pullback.fst q k ▷ Interval) ≫ (cylinderOver g).left := by
  rw [rightCylinderToRelativeFiber, ← cylinderComparison_baseChange g p q w k]
  have h : (SimplicialSliceMappingCylinder.prismIn (pulledArrow g p q w k)).left ≫
      cylinderComparison (gT g p q w k) (pullback.snd p k) (pullback.snd q k)
        (gT_over g p q w k) = (cylinderOver (gT g p q w k)).left :=
    cylinderComparison_prism _ _ _ _
  rw [← Category.assoc, ← Category.assoc, h]
  exact totalToPullback_prism_fst g p q w k

@[reassoc] private theorem rightCylinderToRelativeFiber_target :
    (SimplicialSliceMappingCylinder.targetIn (pulledArrow g p q w k)).left ≫
      rightCylinderToRelativeFiber g p q w k ≫ pullback.fst (relativeBase g p) k =
        pullback.fst p k ≫ (sourceOver g).left := by
  rw [rightCylinderToRelativeFiber, ← cylinderComparison_baseChange g p q w k]
  have h : (SimplicialSliceMappingCylinder.targetIn (pulledArrow g p q w k)).left ≫
      cylinderComparison (gT g p q w k) (pullback.snd p k) (pullback.snd q k)
        (gT_over g p q w k) = (sourceOver (gT g p q w k)).left :=
    cylinderComparison_target _ _ _ _
  rw [← Category.assoc, ← Category.assoc, h]
  exact totalToPullback_target_fst g p q w k

end
end HigherToposTheory.CartesianIntervalCorrespondence

end
