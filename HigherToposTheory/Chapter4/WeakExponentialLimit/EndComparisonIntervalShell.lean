module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonHornShell

/-!
# Relative inner horns for the twisted cylinder

An old vertex is a left or right copy of an interval. At time zero only
its corresponding endpoint is remembered (a fresh vertex). The old
intervals form a chain inside the fresh bounds. We prescribe the entire
old complex, both pure blocks, and every support missing a diagram index.

If a new left endpoint occurs, let `x` be the greatest such endpoint.
Discard the old left copies starting at `x` when computing the second key.
Insert a left copy of `[x,y]`, where `y` is the least new right endpoint,
or, in its absence, the greatest remaining old right endpoint. The interval
is comparable even with all the discarded copies. The opposite construction
works if there are only new right endpoints. Both endpoints of the pivot
are witnessed independently of the pivot, so no boundary data are lost.
-/

public section
open CategoryTheory SSet
universe u
namespace HigherToposTheory.WeakExponentialLimit.IntervalShell
open HornShell
noncomputable section

abbrev Vertex (n : ℕ) := Fin 4 ×ₗ Fin (n+1) ×ₗ Fin (n+1)
variable {n : ℕ}

abbrev tag (v : Vertex n) := (ofLex v).1
abbrev first (v : Vertex n) := (ofLex (ofLex v).2).1
abbrev last (v : Vertex n) := (ofLex (ofLex v).2).2

@[expose] def lo (v : Vertex n) := if tag v = 2 then (last v).rev else first v
@[expose] def hi (v : Vertex n) := if tag v = 1 then (last v).rev else first v

@[expose] def oldL (x y : Fin (n+1)) : Vertex n := toLex (1, toLex (x, y.rev))
@[expose] def oldR (x y : Fin (n+1)) : Vertex n := toLex (2, toLex (y, x.rev))
@[expose] def freshL (x : Fin (n+1)) : Vertex n := toLex (0, toLex (x, x))
@[expose] def freshR (x : Fin (n+1)) : Vertex n := toLex (3, toLex (x, x))

abbrev Old (v : Vertex n) := tag v = 1 ∨ tag v = 2

@[expose] def Fits (u v : Vertex n) : Prop :=
  (Old u → Old v → lo u ≤ lo v ∧ hi v ≤ hi u ∨ lo v ≤ lo u ∧ hi u ≤ hi v) ∧
  (tag u = 0 → Old v → lo u ≤ lo v) ∧ (tag v = 3 → Old u → hi u ≤ hi v) ∧
  (tag u = 0 → tag v = 3 → lo u ≤ hi v)

/-- Common support complex of the normalized cylinder. -/
@[expose] def total (n : ℕ) : Complex (Vertex n) := {s | (∀ v ∈ s, lo v ≤ hi v) ∧
  ∀ u ∈ s, ∀ v ∈ s, Fits u v}

@[expose] def Mixed (s : Set (Vertex n)) : Prop := (∃ v ∈ s, tag v ≤ 1) ∧ (∃ v ∈ s, 2 ≤ tag v) ∧
  (∃ v ∈ s, tag v = 0 ∨ tag v = 3) ∧ ∀ i, ∃ v ∈ s, lo v = i ∨ hi v = i

@[expose] def prescribed (n : ℕ) : Complex (Vertex n) := {s | s ∈ total n ∧ ¬ Mixed s}

theorem closed_total : Closed (total n) := fun _ _ h w ↦
  ⟨fun v hv ↦ w.1 v (h hv), fun u hu v hv ↦ w.2 u (h hu) v (h hv)⟩

private theorem mono_mixed {s t : Set (Vertex n)} (h : s ⊆ t) (w : Mixed s) : Mixed t := by
  obtain ⟨⟨a, ha, l⟩, ⟨b, hb, r⟩, ⟨c, hc, f⟩, k⟩ := w
  exact ⟨⟨a, h ha, l⟩, ⟨b, h hb, r⟩, ⟨c, h hc, f⟩, fun i ↦
    let ⟨v, hv, e⟩ := k i; ⟨v, h hv, e⟩⟩

private theorem closed_prescribed : Closed (prescribed n) := fun _ _ h w ↦
  ⟨closed_total h w.1, mt (mono_mixed h) w.2⟩

private def outer (s : Set (Vertex n)) := {v ∈ s | tag v = 0 ∨ tag v = 3}
private def left (o : Set (Vertex n)) := {v ∈ o | tag v = 0}
private def right (o : Set (Vertex n)) := {v ∈ o | tag v = 3}

open Classical in
private def greatest (f : Vertex n → Fin (n+1)) (s : Set (Vertex n)) : Fin (n+1) :=
  if h : s.Nonempty then ((Set.toFinite (f '' s)).exists_maximal (h.image f)).choose else 0

private theorem greatest_spec (f : Vertex n → Fin (n+1)) (s : Set (Vertex n)) (h : s.Nonempty) :
    (∃ v ∈ s, f v = greatest f s) ∧ ∀ v ∈ s, f v ≤ greatest f s := by
  rw [greatest, dite_eq_left h]
  obtain ⟨h₁, h₂⟩ := ((Set.toFinite (f '' s)).exists_maximal (h.image f)).choose_spec
  exact ⟨h₁, fun v hv ↦ le_of_not_gt fun w ↦ w.not_ge (h₂ ⟨v,hv,rfl⟩ w.le)⟩

private def least (f : Vertex n → Fin (n+1)) (s : Set (Vertex n)) :=
  (greatest (fun v ↦ (f v).rev) s).rev

private theorem least_spec (f : Vertex n → Fin (n+1)) (s : Set (Vertex n)) (h : s.Nonempty) :
    (∃ v ∈ s, f v = least f s) ∧ ∀ v ∈ s, least f s ≤ f v := by
  obtain ⟨⟨u, hu, e⟩, b⟩ := greatest_spec (fun v ↦ (f v).rev) s h
  refine ⟨⟨u, hu, ?_⟩, fun v hv ↦ ?_⟩
  · rw [least, ← e, Fin.rev_rev]
  · rw [least, ← Fin.rev_le_rev, Fin.rev_rev]; exact b v hv

open Classical in
private def keep (o : Set (Vertex n)) (v : Vertex n) : Prop :=
  if (left o).Nonempty then ¬ (tag v = 1 ∧ lo v = greatest lo (left o))
  else ¬ (tag v = 2 ∧ hi v = least hi (right o))

private def core (s : Set (Vertex n)) := {v ∈ s | keep (outer s) v}

open Classical in
private def choosePivot (o c : Set (Vertex n)) : Vertex n :=
  if (left o).Nonempty then oldL (greatest lo (left o))
    (if (right o).Nonempty then least hi (right o) else greatest hi c)
  else oldR (least lo c) (least hi (right o))

private def pivot (s : Set (Vertex n)) := choosePivot (outer s) (core s)

private theorem pivot_spec (s : Set (Vertex n)) : Old (pivot s) ∧ ¬keep (outer s) (pivot s) := by
  unfold pivot keep choosePivot
  split
  · exact ⟨.inl rfl, fun h ↦ h ⟨rfl, rfl⟩⟩
  · exact ⟨.inr rfl, fun h ↦ h ⟨rfl, rfl⟩⟩

private theorem sub_outer (s t : Set (Vertex n)) (h : t ⊆ insert (pivot s) s) :
    outer t ⊆ outer s := by
  rintro v ⟨hv, w⟩
  rcases h hv with e|e
  · subst v; have := (pivot_spec s).1; unfold Old at this; omega
  · exact ⟨e,w⟩

private theorem sub_core (s t : Set (Vertex n)) (h : t ⊆ insert (pivot s) s)
    (e : outer t = outer s) : core t ⊆ core s := by
  rintro v ⟨hv,w⟩
  rw [e] at w
  rcases h hv with a|a
  · subst v; exact ((pivot_spec s).2 w).elim
  · exact ⟨a,w⟩

private theorem stable_aux (s t : Set (Vertex n)) (h : s ⊆ insert (pivot s) t)
    (k : t ⊆ insert (pivot s) s) : pivot t = pivot s := by
  have e : outer t = outer s := by
    apply Set.Subset.antisymm (sub_outer s t k)
    rintro v ⟨hv,w⟩
    rcases h hv with a|a
    · subst v; have := (pivot_spec s).1; unfold Old at this; omega
    · exact ⟨a,w⟩
  have f : core t = core s := by
    apply Set.Subset.antisymm (sub_core s t k e)
    rintro v ⟨hv,w⟩
    rcases h hv with a|a
    · subst v; exact ((pivot_spec s).2 w).elim
    · exact ⟨a, e.symm ▸ w⟩
  unfold pivot; rw [e, f]

private def Good (s : Set (Vertex n)) (p : Vertex n) : Prop :=
  (∃ a ∈ s, tag a < tag p) ∧ (∃ b ∈ s, tag p < tag b) ∧
  (∃ a ∈ s, a ≠ p ∧ lo a = lo p) ∧ (∃ b ∈ s, b ≠ p ∧ hi b = hi p) ∧
  lo p ≤ hi p ∧ ∀ v ∈ s,
    (tag v = 0 → lo v ≤ lo p) ∧ (tag v = 3 → hi p ≤ hi v) ∧
    (Old v → lo p ≤ lo v ∧ hi v ≤ hi p ∨ lo v ≤ lo p ∧ hi p ≤ hi v)

private theorem good_left {s : Set (Vertex n)} (hs : s ∈ total n) (hm : Mixed s)
    (hl : (left (outer s)).Nonempty) : Good s (pivot s) := by
  obtain ⟨⟨a, ⟨⟨ha,_⟩,ta⟩,ea⟩, ma⟩ := greatest_spec lo _ hl
  obtain ⟨b,hb,tb⟩ := hm.2.1
  have tp : tag (pivot s) = 1 := by rw [pivot, choosePivot, ite_eq_left hl]; rfl
  have lp : lo (pivot s) = lo a := by rw [ea, pivot, choosePivot, ite_eq_left hl]; rfl
  have la (v) (hv : v ∈ s) (t : tag v = 0) : lo v ≤ lo (pivot s) :=
    lp.symm ▸ (ea.symm ▸ ma v ⟨⟨hv,.inl t⟩,t⟩)
  have lv (v) (hv : v ∈ s) (t : Old v) : lo (pivot s) ≤ lo v := by
    rw [lp]; exact (hs.2 a ha v hv).2.1 ta t
  refine ⟨⟨a,ha,by omega⟩, ⟨b,hb,by omega⟩, ⟨a,ha,fun e ↦ by subst a; omega,lp.symm⟩, ?_⟩
  by_cases hr : (right (outer s)).Nonempty
  · obtain ⟨⟨c, ⟨⟨hc,_⟩,tc⟩,ec⟩, mc⟩ := least_spec hi _ hr
    have rp : hi (pivot s) = hi c := by
      rw [ec, pivot, choosePivot, ite_eq_left hl, ite_eq_left hr]
      exact Fin.rev_rev _
    refine ⟨⟨c,hc,fun e ↦ by subst c; omega,rp.symm⟩, ?_, fun v hv ↦ ⟨la v hv, ?_, ?_⟩⟩
    · rw [lp,rp]; exact (hs.2 a ha c hc).2.2.2 ta tc
    · intro t; rw [rp,ec]; exact mc v ⟨⟨hv,.inr t⟩,t⟩
    · intro t; rw [rp]; exact .inl ⟨lv v hv t, (hs.2 v hv c hc).2.2.1 tc t⟩
  have nr (v) (hv : v ∈ s) (t : tag v = 3) : False := hr ⟨v,⟨hv,.inr t⟩,t⟩
  have kb : b ∈ core s := ⟨hb, by rw [keep, ite_eq_left hl]; omega⟩
  obtain ⟨⟨c, hcs, ec⟩, mc⟩ := greatest_spec hi (core s) ⟨b,kb⟩
  have hc := hcs.1
  have ne : c ≠ pivot s := fun e ↦ (pivot_spec s).2 (e ▸ hcs.2)
  have rp : hi (pivot s) = hi c := by
    rw [ec, pivot, choosePivot, ite_eq_left hl, ite_eq_right hr]
    exact Fin.rev_rev _
  have tb' : Old b := (by decide : ∀ t : Fin 4, 2 ≤ t → t ≠ 3 → t = 1 ∨ t = 2) _ tb (nr b hb)
  refine ⟨⟨c,hc,ne,rp.symm⟩, ?_, fun v hv ↦ ⟨la v hv, fun t ↦ (nr v hv t).elim, ?_⟩⟩
  · rw [rp,ec]; exact (lv b hb tb').trans ((hs.1 b hb).trans (mc b kb))
  intro t
  by_cases k : keep (outer s) v
  · rw [rp,ec]; exact .inl ⟨lv v hv t, mc v ⟨hv,k⟩⟩
  rw [keep, ite_eq_left hl, not_not] at k
  have e : lo v = lo (pivot s) := k.2.trans (ea.symm.trans lp.symm)
  rcases le_total (hi v) (hi (pivot s)) with h|h
  · exact .inl ⟨e.ge,h⟩
  · exact .inr ⟨e.le,h⟩

private theorem good {s : Set (Vertex n)} (w : s ∈ total n \ prescribed n) : Good s (pivot s) := by
  have hs := w.1
  have hm : Mixed s := by by_contra h; exact w.2 ⟨hs,h⟩
  by_cases hl : (left (outer s)).Nonempty
  · exact good_left hs hm hl
  have nl (v) (hv : v ∈ s) (t : tag v = 0) : False := hl ⟨v,⟨hv,.inl t⟩,t⟩
  obtain ⟨b,hb,tb⟩ := hm.1
  have hr : (right (outer s)).Nonempty := by
    obtain ⟨v,hv,h|h⟩ := hm.2.2.1
    · exact (nl v hv h).elim
    · exact ⟨v,⟨hv,.inr h⟩,h⟩
  obtain ⟨⟨a, ⟨⟨ha,_⟩,ta⟩,ea⟩, ma⟩ := least_spec hi _ hr
  have tp : tag (pivot s) = 2 := by rw [pivot, choosePivot, ite_eq_right hl]; rfl
  have rp : hi (pivot s) = hi a := by rw [ea, pivot, choosePivot, ite_eq_right hl]; rfl
  have ra (v) (hv : v ∈ s) (t : tag v = 3) : hi (pivot s) ≤ hi v := by
    rw [rp, ea]; exact ma v ⟨⟨hv,.inr t⟩,t⟩
  have rv (v) (hv : v ∈ s) (t : Old v) : hi v ≤ hi (pivot s) := by
    rw [rp]; exact (hs.2 v hv a ha).2.2.1 ta t
  have kb : b ∈ core s := ⟨hb, by rw [keep, ite_eq_right hl]; omega⟩
  obtain ⟨⟨c, hcs, ec⟩, mc⟩ := least_spec lo (core s) ⟨b,kb⟩
  have hc := hcs.1
  have ne : c ≠ pivot s := fun e ↦ (pivot_spec s).2 (e ▸ hcs.2)
  have lp : lo (pivot s) = lo c := by
    rw [ec, pivot, choosePivot, ite_eq_right hl]
    exact Fin.rev_rev _
  have tb' : Old b := (by decide : ∀ t : Fin 4, t ≤ 1 → t ≠ 0 → t = 1 ∨ t = 2) _ tb (nl b hb)
  refine ⟨⟨b,hb,by omega⟩, ⟨a,ha,by omega⟩, ⟨c,hc,ne,lp.symm⟩,
    ⟨a,ha,fun e ↦ by subst a; omega,rp.symm⟩, ?_, fun v hv ↦ ⟨fun t ↦ (nl v hv t).elim, ra v hv, ?_⟩⟩
  · rw [lp,ec]; exact (mc b kb).trans ((hs.1 b hb).trans (rv b hb tb'))
  intro t
  by_cases k : keep (outer s) v
  · rw [lp,ec]; exact .inl ⟨mc v ⟨hv,k⟩, rv v hv t⟩
  rw [keep, ite_eq_right hl, not_not] at k
  have e : hi v = hi (pivot s) := k.2.trans (ea.symm.trans rp.symm)
  rcases le_total (lo v) (lo (pivot s)) with h|h
  · exact .inr ⟨h,e.ge⟩
  · exact .inl ⟨h,e.le⟩

private theorem add {s : Set (Vertex n)} (w : s ∈ total n \ prescribed n) :
    insert (pivot s) s ∈ total n := by
  have hs := w.1
  obtain ⟨-, -, -, -, le, b⟩ := good w
  have tp := (pivot_spec s).1
  have nl : tag (pivot s) ≠ 0 := by unfold Old at tp; omega
  have nr : tag (pivot s) ≠ 3 := by unfold Old at tp; omega
  constructor
  · rintro v (rfl|h)
    · exact le
    · exact hs.1 _ h
  rintro u (rfl|hu) v (rfl|hv)
  · exact ⟨fun _ _ ↦ .inl ⟨le_rfl,le_rfl⟩, fun h ↦ (nl h).elim, fun h ↦ (nr h).elim,
      fun h ↦ (nl h).elim⟩
  · exact ⟨fun _ ↦ (b v hv).2.2, fun h ↦ (nl h).elim, fun h _ ↦ (b v hv).2.1 h, fun h ↦ (nl h).elim⟩
  · exact ⟨fun h _ ↦ ((b u hu).2.2 h).symm, fun h _ ↦ (b u hu).1 h, fun h ↦ (nr h).elim,
      fun _ h ↦ (nr h).elim⟩
  · exact hs.2 u hu v hv

private theorem drop {s : Set (Vertex n)} (w : s ∈ total n \ prescribed n) :
    s \ {pivot s} ∉ prescribed n := by
  have hm : Mixed s := by by_contra h; exact w.2 ⟨w.1,h⟩
  obtain ⟨⟨a,ha,ta⟩, ⟨b,hb,tb⟩, ⟨l,hl,nl,el⟩, ⟨r,hr,nr,er⟩, -⟩ := good w
  have tp := (pivot_spec s).1
  unfold Old at tp
  intro h
  apply h.2
  refine ⟨⟨a,⟨ha,fun e ↦ ta.ne (congrArg tag (show a = pivot s from e))⟩,by omega⟩,
    ⟨b,⟨hb,?_⟩,by omega⟩, ?_, ?_⟩
  · exact fun e ↦ tb.ne (congrArg tag (show b = pivot s from e).symm)
  · obtain ⟨v,hv,t⟩ := hm.2.2.1
    exact ⟨v, ⟨hv, fun e ↦ by change v = pivot s at e; subst v; omega⟩, t⟩
  · intro i
    obtain ⟨v,hv,e⟩ := hm.2.2.2 i
    by_cases ne : v = pivot s
    · subst v
      rcases e with e|e
      · exact ⟨l,⟨hl,nl⟩,.inl (el.trans e)⟩
      · exact ⟨r,⟨hr,nr⟩,.inr (er.trans e)⟩
    · exact ⟨v,⟨hv,ne⟩,e⟩

private def matching (n : ℕ) : Matching (prescribed n) (total n) where
  outer := outer
  core := core
  pivot := pivot
  inside := fun _ w ↦ by
    obtain ⟨⟨a,ha,ta⟩,⟨b,hb,tb⟩,-⟩ := good w
    exact ⟨⟨a,ha,Prod.Lex.lt_iff.mpr (.inl ta)⟩,⟨b,hb,Prod.Lex.lt_iff.mpr (.inl tb)⟩⟩
  add := fun _ ↦ add
  drop := fun _ ↦ drop
  keys := fun s _ t _ h ↦ ⟨sub_outer s t h, fun e ↦ ⟨sub_core s t h e, fun f ↦ by
    unfold pivot; rw [e,f]⟩⟩
  stable := fun s _ t _ h k ↦ stable_aux s t k h

/-- A single relative filler on all chambers, including their shared faces. -/
theorem extend {C : SSet.{u}} [C.Quasicategory] (a : Data C (prescribed n)) :
    ∃ b : Data C (total n), Agrees a b :=
  (matching n).extend closed_prescribed closed_total (fun _ h ↦ h.1) a

end
end HigherToposTheory.WeakExponentialLimit.IntervalShell
