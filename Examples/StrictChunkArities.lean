module

public import Examples.StrictChunkIncomingFan
public import Examples.StrictChunkOutgoingFan
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Simultaneous small arities and countable chunk closure (Hub #3400)

In Lean's universe hierarchy, `Type u` inside `Type (u + 1)` acts as the small-set universe of
[Hub #3400](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3400)
without any extra large-cardinal axiom. We construct one fixed transfinite arity system
`smallArities : Arities.{u + 1}` indexed by cardinal pairs `β ≤ α` in `Cardinal.{u}` under the
lexicographic order:

1. `small_label` and `small_obj`: `smallArities` preserves `Small.{u}` on all padded middle
   categories `Obj smallArities G D` whenever `D.Z` and `D.T` are `Small.{u}`.
2. `smallGap`: **every** `Small.{u}` middle datum `D : Middle.{u + 1}` with `Unequal D.t` admits a
   canonical arity gap in `smallArities`, discharging the per-fan `Gap` hypothesis simultaneously
   for all `Small.{u}` incoming (`Incoming.Fan.smallFactored`) and outgoing
   (`Outgoing.Fan.smallFactored`) fans, together with their mapping-groupoid and nerve functors.
3. `ClosureIndex` and `closureObj`: closing the lifted three-object groupoid `seedW` (`ULift W`)
   through countably many stages `n : ℕ` under all finite (`ULift (Fin k)`-indexed) ambient and
   projective incoming and outgoing fans produces a `Small.{u}` family of `Small.{u}` unequal-component
   thin groupoids closed under both chunk factorization operations (HTT A.3.4.1, A.3.4.9, A.3.4.15).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Cardinal

namespace HigherToposTheory.Examples.UnequalComponents.Padding

universe u v

instance small_sigma_univ {α : Type v} {β : α → Type*} [Small.{u} α] [∀ a, Small.{u} (β a)] :
    Small.{u} (Σ a, β a) := by
  let S : Type u := Σ a' : Shrink.{u} α, Shrink.{u} (β ((equivShrink α).symm a'))
  have : Small.{u} S := inferInstance
  refine small_of_surjective
    (f := fun p : S ↦ (⟨(equivShrink α).symm p.1, (equivShrink _).symm p.2⟩ : Σ a, β a)) ?_
  rintro ⟨a, b⟩
  let a' : Shrink.{u} α := equivShrink α a
  have aux : ∀ (x : α) (_ : (equivShrink α).symm a' = x) (y : β x),
      ∃ b' : Shrink.{u} (β ((equivShrink α).symm a')),
        (⟨(equivShrink α).symm a', (equivShrink _).symm b'⟩ : Σ a, β a) = ⟨x, y⟩ := by
    rintro _ rfl y
    exact ⟨equivShrink _ y, by simp⟩
  obtain ⟨b', hb'⟩ := aux a ((equivShrink α).symm_apply_apply a) b
  exact ⟨⟨a', b'⟩, hb'⟩

/-- Cardinal pairs `(α, β)` in `Cardinal.{u}` with `β ≤ α`, bounding predecessors at each stage. -/
abbrev ArityPair : Type (u + 1) :=
  {p : Cardinal.{u} × Cardinal.{u} // p.2 ≤ p.1}

/-- One fixed arity system in `Type (u + 1)` covering every `Small.{u}` fan simultaneously. -/
noncomputable def smallArities : Arities.{u + 1} where
  I := ArityPair.{u}
  A p := ULift.{u + 1, u} p.val.1.out
  B p := ULift.{u + 1, u} p.val.2.out
  earlier p q := Prod.Lex (· < ·) (· < ·) p.val q.val
  wf := InvImage.wf Subtype.val (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

instance small_smallArities_A (i : smallArities.{u}.I) : Small.{u} (smallArities.{u}.A i) :=
  Small.mk' Equiv.ulift

instance small_smallArities_B (i : smallArities.{u}.I) : Small.{u} (smallArities.{u}.B i) :=
  Small.mk' Equiv.ulift

theorem earlier_le_fst {j i : smallArities.{u}.I} (h : smallArities.{u}.earlier j i) :
    j.val.1 ≤ i.val.1 := by
  change Prod.Lex (· < ·) (· < ·) j.val i.val at h
  rcases j with ⟨⟨a₁, b₁⟩, _⟩
  rcases i with ⟨⟨a₂, b₂⟩, _⟩
  cases h with
  | left _ _ hlt => exact le_of_lt hlt
  | right _ _ => exact le_rfl

instance small_arityPair_le (α : Cardinal.{u}) :
    Small.{u} {i : smallArities.{u}.I // i.val.1 ≤ α} := by
  refine small_of_injective
    (β := Set.Iic α × Set.Iic α)
    (f := fun p ↦ (⟨p.val.val.1, p.property⟩, ⟨p.val.val.2, le_trans p.val.property p.property⟩))
    ?_
  rintro ⟨⟨⟨a₁, b₁⟩, _⟩, _⟩ ⟨⟨⟨a₂, b₂⟩, _⟩, _⟩ h
  have h1 : a₁ = a₂ := congrArg (fun x : Set.Iic α × Set.Iic α ↦ x.1.val) h
  have h2 : b₁ = b₂ := congrArg (fun x : Set.Iic α × Set.Iic α ↦ x.2.val) h
  subst h1 h2
  rfl

instance small_earlier_smallArities (i : smallArities.{u}.I) :
    Small.{u} {j : smallArities.{u}.I // smallArities.{u}.earlier j i} :=
  small_of_injective
    (β := {j : smallArities.{u}.I // j.val.1 ≤ i.val.1})
    (f := fun p ↦ ⟨p.val, earlier_le_fst p.property⟩)
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

instance small_label (G : Type) (i : smallArities.{u}.I) :
    Small.{u} (Label smallArities.{u} G i) := by
  refine WellFounded.induction (C := fun k ↦ Small.{u} (Label smallArities.{u} G k))
    smallArities.{u}.wf i fun k ih ↦ ?_
  have eq : Label smallArities.{u} G k =
      (Code smallArities.{u} G k (fun j _ ↦ Label smallArities.{u} G j) → Prop) := by
    unfold Label
    rw [WellFounded.fix_eq]
  rw [eq]
  let Ck := Code smallArities.{u} G k (fun j _ ↦ Label smallArities.{u} G j)
  have hCode : Small.{u} Ck :=
    @small_sum.{u} _ _ _ (@small_sigma_univ.{u, u + 1} _ _ _ fun j ↦
      @small_prod.{u} _ _ _ (@small_prod.{u} _ _ _ (@small_prod.{u} _ _ _
        (@small_prod.{u} _ _ (small_zero.{u} G) (ih j.val j.property)))))
  open Classical in
  let e := @equivShrink.{u} Ck hCode
  exact Small.mk' (S := @Shrink.{u} Ck hCode → Bool)
    { toFun := fun P s ↦ decide (P (e.symm s))
      invFun := fun f c ↦ f (e c) = true
      left_inv := fun P ↦ funext fun c ↦ propext (by simp)
      right_inv := fun f ↦ funext fun s ↦ by simp }

instance small_obj (G : Type) (D : Middle.{u + 1}) [Small.{u} D.Z] [Small.{u} D.T] :
    Small.{u} (Obj smallArities.{u} G D) := by
  let α : Cardinal.{u} := #(Shrink.{u} (D.Z ⊕ D.T))
  have bound (i : smallArities.{u}.I) (a : smallArities.{u}.A i → D.Z ⊕ D.T)
      (ha : Function.Injective a) : i.val.1 ≤ α := by
    have hinj : Function.Injective (equivShrink (D.Z ⊕ D.T) ∘ a ∘ ULift.up) :=
      (equivShrink (D.Z ⊕ D.T)).injective.comp (ha.comp ULift.up_injective)
    simpa only [Cardinal.mk_out] using Cardinal.mk_le_of_injective hinj
  let Target := D.Z ⊕
    (Σ p : {i : smallArities.{u}.I // i.val.1 ≤ α},
      D.Z × (smallArities.{u}.A p.val → D.Z ⊕ D.T) ×
        (smallArities.{u}.B p.val → D.T) × G × Label smallArities.{u} G p.val)
  let enc : Obj smallArities.{u} G D → Target
    | .old z => .inl z
    | .copy z i a b g l ha _ _ => .inr ⟨⟨i, bound i a ha⟩, z, a, b, g, l⟩
  refine small_of_injective (f := enc) ?_
  intro x y h
  cases x <;> cases y <;> simp only [enc] at h
  · exact congrArg Obj.old (Sum.inl.inj h)
  · cases h
  · cases h
  · rename_i z₁ i₁ a₁ b₁ g₁ l₁ ha₁ hb₁ hc₁ z₂ i₂ a₂ b₂ g₂ l₂ ha₂ hb₂ hc₂
    have hs := Sigma.mk.inj (Sum.inr.inj h)
    have hi : i₁ = i₂ := congrArg Subtype.val hs.1
    subst hi
    obtain ⟨hz, h1⟩ := Prod.mk.inj (eq_of_heq hs.2)
    obtain ⟨ha, h2⟩ := Prod.mk.inj h1
    obtain ⟨hb, h3⟩ := Prod.mk.inj h2
    obtain ⟨hg, hl⟩ := Prod.mk.inj h3
    subst hz ha hb hg hl
    rfl

section SmallGap

noncomputable def fiberCard (D : Middle.{u + 1}) [Small.{u} D.T] (c : Bool) : Cardinal.{u} :=
  #(Shrink.{u} {x : D.T // D.t x = c})

theorem fiberCard_le_total (D : Middle.{u + 1}) [Small.{u} D.Z] [Small.{u} D.T] (c : Bool) :
    fiberCard.{u} D c ≤ #(Shrink.{u} (D.Z ⊕ D.T)) := by
  have hinj : Function.Injective
      (fun s : Shrink.{u} {x : D.T // D.t x = c} ↦
        equivShrink (D.Z ⊕ D.T) (.inr ((equivShrink {x : D.T // D.t x = c}).symm s).val)) := by
    intro s₁ s₂ h
    have h1 := Sum.inr.inj ((equivShrink (D.Z ⊕ D.T)).injective h)
    exact (equivShrink _).symm.injective (Subtype.ext h1)
  exact Cardinal.mk_le_of_injective hinj

theorem fiberCard_ne (D : Middle.{u + 1}) [Small.{u} D.T] (hne : Unequal D.t) :
    fiberCard.{u} D false ≠ fiberCard.{u} D true := by
  intro heq
  obtain ⟨e₀⟩ := Cardinal.eq.mp heq
  let e : {x : D.T // D.t x = false} ≃ {x : D.T // D.t x = true} :=
    (equivShrink _).trans (e₀.trans (equivShrink _).symm)
  exact hne ⟨e, e.symm, e.left_inv, e.right_inv⟩

/-- Canonical larger component color of a `Small.{u}` center. -/
noncomputable def largeColor (D : Middle.{u + 1}) [Small.{u} D.T] : Bool :=
  open Classical in
  if fiberCard.{u} D false < fiberCard.{u} D true then true else false

theorem fiberCard_lt_largeColor (D : Middle.{u + 1}) [Small.{u} D.T] (hne : Unequal D.t) :
    fiberCard.{u} D (!(largeColor D)) < fiberCard.{u} D (largeColor D) := by
  unfold largeColor
  rcases lt_or_gt_of_ne (fiberCard_ne D hne) with hlt | hgt
  · rw [ite_eq_left hlt]
    exact hlt
  · have hnot : ¬ fiberCard.{u} D false < fiberCard.{u} D true := not_lt_of_gt hgt
    rw [ite_eq_right hnot]
    exact hgt

/-- Every `Small.{u}` middle datum with unequal center components has a canonical arity gap in
`smallArities`, with no finite-enumeration or inaccessible-cardinal assumption. -/
noncomputable def smallGap (D : Middle.{u + 1}) [Small.{u} D.Z] [Small.{u} D.T]
    (hne : Unequal D.t) :
    Gap smallArities.{u} D (!(largeColor D)) (largeColor D) := by
  let large := largeColor D
  let α : Cardinal.{u} := #(Shrink.{u} (D.Z ⊕ D.T))
  let β : Cardinal.{u} := fiberCard.{u} D large
  let idx : smallArities.{u}.I := ⟨(α, β), fiberCard_le_total D large⟩
  have hα : #α.out = #(Shrink.{u} (D.Z ⊕ D.T)) := Cardinal.mk_out α
  have eA₀ : α.out ≃ Shrink.{u} (D.Z ⊕ D.T) := Classical.choice (Cardinal.eq.mp hα)
  let eA : smallArities.{u}.A idx ≃ D.Z ⊕ D.T :=
    Equiv.ulift.trans (eA₀.trans (equivShrink (D.Z ⊕ D.T)).symm)
  have hβ : #β.out = #(Shrink.{u} {x : D.T // D.t x = large}) := Cardinal.mk_out β
  have eB₀ : β.out ≃ Shrink.{u} {x : D.T // D.t x = large} :=
    Classical.choice (Cardinal.eq.mp hβ)
  let eB : smallArities.{u}.B idx ≃ {x : D.T // D.t x = large} :=
    Equiv.ulift.trans (eB₀.trans (equivShrink {x : D.T // D.t x = large}).symm)
  refine
    { i := idx
      into := eA
      back := eA.symm
      into_inj := eA.injective
      back_inj := eA.symm.injective
      tuple := fun k ↦ (eB k).val
      inj := fun _ _ h ↦ eB.injective (Subtype.ext h)
      valid := fun k ↦ (eB k).property
      prior := ?_ }
  intro j a b ha hb hsmall
  have hja : j.val.1 ≤ α := by
    have hinj : Function.Injective (equivShrink (D.Z ⊕ D.T) ∘ a ∘ ULift.up) :=
      (equivShrink (D.Z ⊕ D.T)).injective.comp (ha.comp ULift.up_injective)
    simpa only [Cardinal.mk_out] using Cardinal.mk_le_of_injective hinj
  have hjb_le : j.val.2 ≤ fiberCard.{u} D (!large) := by
    let toSmall : j.val.2.out → Shrink.{u} {x : D.T // D.t x = !large} :=
      fun k ↦ equivShrink _ ⟨b (ULift.up k), hsmall (ULift.up k)⟩
    have hinj : Function.Injective toSmall := fun k₁ k₂ h ↦ by
      have h1 := congrArg Subtype.val ((equivShrink _).injective h)
      exact ULift.up_injective (hb h1)
    change j.val.2 ≤ #(Shrink.{u} {x : D.T // D.t x = !large})
    simpa only [Cardinal.mk_out] using Cardinal.mk_le_of_injective hinj
  have hjb : j.val.2 < β := lt_of_le_of_lt hjb_le (fiberCard_lt_largeColor D hne)
  change Prod.Lex (· < ·) (· < ·) j.val (α, β)
  rcases j with ⟨⟨α', β'⟩, _⟩
  dsimp at hja hjb
  rcases lt_or_eq_of_le hja with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · exact Prod.Lex.right _ hjb

end SmallGap

section SimultaneousFans

instance small_incomingMiddleZ {I : Type (u + 1)} [Small.{u} I] (d : Incoming.Fan.{u + 1} I)
    [∀ i, Small.{u} (d.X i)] [Small.{u} d.Y] :
    Small.{u} (Incoming.middle d.input.data).Z :=
  inferInstanceAs (Small.{u} (d.SumX ⊕ Bool × d.Y))

instance small_incomingMiddleT {I : Type (u + 1)} (d : Incoming.Fan.{u + 1} I) [Small.{u} d.Y] :
    Small.{u} (Incoming.middle d.input.data).T :=
  inferInstanceAs (Small.{u} d.Y)

/-- Any `Small.{u}`-indexed incoming fan of `Small.{u}` categories factors through an unequal-component
`Small.{u}` middle using the single fixed `smallArities`. -/
noncomputable def Incoming.Fan.smallFactored {I : Type (u + 1)} [Small.{u} I]
    (d : Incoming.Fan.{u + 1} I) [∀ i, Small.{u} (d.X i)] [Small.{u} d.Y] :
    Incoming.Fan.{u + 1} I :=
  d.factored smallArities.{u} (smallGap (Incoming.middle d.input.data) d.unequal)

instance Incoming.Fan.small_smallFactored {I : Type (u + 1)} [Small.{u} I]
    (d : Incoming.Fan.{u + 1} I) [∀ i, Small.{u} (d.X i)] [Small.{u} d.Y] :
    Small.{u} d.smallFactored.Y :=
  inferInstanceAs (Small.{u} (Obj smallArities.{u} Bool (Incoming.middle d.input.data)))

noncomputable def Incoming.Fan.smallProjectionMap {I : Type (u + 1)} [Small.{u} I]
    (d : Incoming.Fan.{u + 1} I) [∀ i, Small.{u} (d.X i)] [Small.{u} d.Y] :
    Incoming.Fan.Maps d.smallFactored d :=
  d.projectionMap smallArities.{u} (smallGap (Incoming.middle d.input.data) d.unequal)

noncomputable def Incoming.Fan.smallFactoredMaps {I : Type (u + 1)} [Small.{u} I]
    (d e : Incoming.Fan.{u + 1} I) [∀ i, Small.{u} (d.X i)] [Small.{u} d.Y]
    [∀ i, Small.{u} (e.X i)] [Small.{u} e.Y] :
    Incoming.Fan.Maps d e ⥤ Incoming.Fan.Maps d.smallFactored e.smallFactored :=
  Incoming.Fan.factoredMaps d e smallArities.{u}
    (smallGap (Incoming.middle d.input.data) d.unequal)
    (smallGap (Incoming.middle e.input.data) e.unequal)

instance small_thin_iso {C : Type (u + 1)} [SmallCategory C] [Quiver.IsThin C]
    (x y : C) : Small.{u} (x ≅ y) := by
  have : Subsingleton (x ≅ y) := ⟨fun _ _ ↦ Iso.ext (Subsingleton.elim _ _)⟩
  infer_instance

instance small_outgoingMiddleZ {I : Type (u + 1)} [Small.{u} I] (d : Outgoing.Fan.{u + 1} I)
    [Small.{u} d.X] [∀ i, Small.{u} (d.Y i)] :
    Small.{u} d.output.middle.Z := by
  have hPath : Small.{u} d.output.Path :=
    @small_sigma_univ.{u, u + 1} d.X _ _ fun x ↦
      @small_sigma_univ.{u, u + 1} d.ProdY _ _ fun y ↦
        @small_thin_iso.{u} d.ProdY _ _ (d.output.F.obj x) y
  exact @small_sum.{u} d.X (Bool × d.output.Path) _
    (@small_prod.{u} Bool d.output.Path (small_zero.{u} Bool) hPath)

instance small_outgoingMiddleT {I : Type (u + 1)} (d : Outgoing.Fan.{u + 1} I) [Small.{u} d.X] :
    Small.{u} d.output.middle.T :=
  inferInstanceAs (Small.{u} d.X)

/-- Any `Small.{u}`-indexed outgoing fan of `Small.{u}` categories factors through an unequal-component
`Small.{u}` middle using the same fixed `smallArities`. -/
noncomputable def Outgoing.Fan.smallFactored {I : Type (u + 1)} [Small.{u} I]
    (d : Outgoing.Fan.{u + 1} I) [Small.{u} d.X] [∀ i, Small.{u} (d.Y i)] :
    Outgoing.Fan.{u + 1} I :=
  d.factored smallArities.{u} (smallGap d.output.middle d.unequal)

instance Outgoing.Fan.small_smallFactored {I : Type (u + 1)} [Small.{u} I]
    (d : Outgoing.Fan.{u + 1} I) [Small.{u} d.X] [∀ i, Small.{u} (d.Y i)] :
    Small.{u} d.smallFactored.X :=
  inferInstanceAs (Small.{u} (Obj smallArities.{u} Bool d.output.middle))

noncomputable def Outgoing.Fan.smallInclusionMap {I : Type (u + 1)} [Small.{u} I]
    (d : Outgoing.Fan.{u + 1} I) [Small.{u} d.X] [∀ i, Small.{u} (d.Y i)] :
    Outgoing.Fan.Maps d d.smallFactored :=
  d.inclusionMap smallArities.{u} (smallGap d.output.middle d.unequal)

noncomputable def Outgoing.Fan.smallFactoredMaps {I : Type (u + 1)} [Small.{u} I]
    (d e : Outgoing.Fan.{u + 1} I) [Small.{u} d.X] [∀ i, Small.{u} (d.Y i)]
    [Small.{u} e.X] [∀ i, Small.{u} (e.Y i)] :
    Outgoing.Fan.Maps d e ⥤ Outgoing.Fan.Maps d.smallFactored e.smallFactored :=
  Outgoing.Fan.factoredMaps d e smallArities.{u}
    (smallGap d.output.middle d.unequal) (smallGap e.output.middle e.unequal)

end SimultaneousFans

section CountableClosure

/-- A `Small.{u}` thin groupoid in `Type (u + 1)` with two unequal components. -/
structure ChunkObj where
  Carrier : Type (u + 1)
  [cat : SmallCategory Carrier]
  [thin : Quiver.IsThin Carrier]
  [small : Small.{u} Carrier]
  p : Carrier → Bool
  surj : Function.Surjective p
  hc : ∀ x y : Carrier, Nonempty (x ⟶ y) ↔ p x = p y
  unequal : Unequal p

attribute [instance] ChunkObj.cat ChunkObj.thin ChunkObj.small

instance chunkObjIsGroupoid (C : ChunkObj.{u}) : IsGroupoid C.Carrier := by
  constructor
  intro x y f
  obtain ⟨g⟩ := (C.hc y x).mpr ((C.hc x y).mp ⟨f⟩).symm
  exact ⟨⟨g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Functors between `Small.{u}` thin categories form a `Small.{u}` type. -/
instance small_thin_functor (X Y : Type (u + 1)) [SmallCategory X] [SmallCategory Y]
    [Quiver.IsThin Y] [Small.{u} X] [Small.{u} Y] : Small.{u} (X ⥤ Y) :=
  small_of_injective (β := X → Y) (f := Functor.obj) fun _ _ h ↦
    CategoryTheory.Functor.ext (congrFun h) (fun _ _ _ ↦ Subsingleton.elim _ _)

abbrev SeedWCarrier : Type (u + 1) := ULift.{u + 1} W

instance seedWCategory : SmallCategory SeedWCarrier.{u} where
  Hom x y := ULift.{u + 1} (x.down ⟶ y.down)
  id x := ⟨𝟙 x.down⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance seedWThin : Quiver.IsThin SeedWCarrier.{u} := fun _ _ ↦
  ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩

instance seedWSmall : Small.{u} SeedWCarrier.{u} :=
  Small.mk' (Equiv.ulift.trans (Equiv.ulift.{u}.symm))

/-- The lifted three-object groupoid `ULift W` as the stage-0 seed in `ChunkObj.{u}`. -/
def seedW : ChunkObj.{u} where
  Carrier := SeedWCarrier.{u}
  p x := component x.down
  surj b := ⟨⟨rep b⟩, component_rep b⟩
  hc x y :=
    ⟨fun ⟨f⟩ ↦ (show WArrow x.down y.down from f.down).down,
      fun h ↦ ⟨ULift.up (⟨h⟩ : WArrow x.down y.down)⟩⟩
  unequal := by
    rintro ⟨f, g, hgf, hfg⟩
    refine UnequalComponents.unequal
      ⟨fun x ↦ ⟨(f ⟨⟨x.val⟩, x.property⟩).val.down, (f ⟨⟨x.val⟩, x.property⟩).property⟩,
       fun y ↦ ⟨(g ⟨⟨y.val⟩, y.property⟩).val.down, (g ⟨⟨y.val⟩, y.property⟩).property⟩,
       fun x ↦ Subtype.ext (congrArg (fun z ↦ z.val.down) (hgf ⟨⟨x.val⟩, x.property⟩)),
       fun y ↦ Subtype.ext (congrArg (fun z ↦ z.val.down) (hfg ⟨⟨y.val⟩, y.property⟩))⟩

/-- Specification of a finite (`ULift (Fin k)`-indexed) incoming equivariant fan over an indexed
family of chunk objects. Taking `A i = 𝟭 _` and `B = 𝟭 _` recovers the ambient case. -/
structure IncomingSpec {S : Type (u + 1)} (C : S → ChunkObj.{u}) where
  k : ℕ
  center : S
  branch : ULift.{u + 1} (Fin k) → S
  F : ∀ i, (C (branch i)).Carrier ⥤ (C center).Carrier
  A : ∀ i, (C (branch i)).Carrier ⥤ (C (branch i)).Carrier
  B : (C center).Carrier ⥤ (C center).Carrier
  aa : ∀ i, A i ⋙ A i = 𝟭 _
  bb : B ⋙ B = 𝟭 _
  comm : ∀ i, A i ⋙ F i = F i ⋙ B

def IncomingSpec.toFan {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : IncomingSpec C) : Incoming.Fan.{u + 1} (ULift.{u + 1} (Fin s.k)) where
  X i := (C (s.branch i)).Carrier
  Y := (C s.center).Carrier
  F := s.F
  A := s.A
  B := s.B
  aa := s.aa
  bb := s.bb
  comm := s.comm
  p := (C s.center).p
  surj := (C s.center).surj
  hc := (C s.center).hc
  unequal := (C s.center).unequal

instance IncomingSpec.small_toFan_X {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : IncomingSpec C) (i : ULift.{u + 1} (Fin s.k)) : Small.{u} (s.toFan.X i) :=
  (C (s.branch i)).small

instance IncomingSpec.small_toFan_Y {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : IncomingSpec C) : Small.{u} s.toFan.Y :=
  (C s.center).small

noncomputable def IncomingSpec.middleObj {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : IncomingSpec C) : ChunkObj.{u} where
  Carrier := s.toFan.input.Z smallArities.{u}
  p := s.toFan.smallFactored.p
  surj := s.toFan.smallFactored.surj
  hc := s.toFan.smallFactored.hc
  unequal := s.toFan.smallFactored.unequal

instance small_incomingSpec {S : Type (u + 1)} [Small.{u} S] (C : S → ChunkObj.{u}) :
    Small.{u} (IncomingSpec C) := by
  let Pack :=
    Σ (k : ℕ) (center : S) (branch : ULift.{u + 1} (Fin k) → S),
      (∀ i, (C (branch i)).Carrier ⥤ (C center).Carrier) ×
      (∀ i, (C (branch i)).Carrier ⥤ (C (branch i)).Carrier) ×
      ((C center).Carrier ⥤ (C center).Carrier)
  refine small_of_injective (β := Pack)
    (f := fun s ↦ ⟨s.k, s.center, s.branch, s.F, s.A, s.B⟩) ?_
  rintro ⟨k₁, c₁, b₁, F₁, A₁, B₁, _, _, _⟩ ⟨k₂, c₂, b₂, F₂, A₂, B₂, _, _, _⟩ h
  have hk : k₁ = k₂ := (Sigma.mk.inj h).1
  subst hk
  have h1 := eq_of_heq (Sigma.mk.inj h).2
  have hc : c₁ = c₂ := (Sigma.mk.inj h1).1
  subst hc
  have h2 := eq_of_heq (Sigma.mk.inj h1).2
  have hb : b₁ = b₂ := (Sigma.mk.inj h2).1
  subst hb
  obtain ⟨hF, h3⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)
  obtain ⟨hA, hB⟩ := Prod.mk.inj h3
  subst hF hA hB
  rfl

/-- Specification of a finite (`ULift (Fin k)`-indexed) outgoing equivariant fan over an indexed
family of chunk objects. Taking `A = 𝟭 _` and `B i = 𝟭 _` recovers the ambient case. -/
structure OutgoingSpec {S : Type (u + 1)} (C : S → ChunkObj.{u}) where
  k : ℕ
  center : S
  branch : ULift.{u + 1} (Fin k) → S
  F : ∀ i, (C center).Carrier ⥤ (C (branch i)).Carrier
  A : (C center).Carrier ⥤ (C center).Carrier
  B : ∀ i, (C (branch i)).Carrier ⥤ (C (branch i)).Carrier
  aa : A ⋙ A = 𝟭 _
  bb : ∀ i, B i ⋙ B i = 𝟭 _
  comm : ∀ i, A ⋙ F i = F i ⋙ B i

def OutgoingSpec.toFan {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : OutgoingSpec C) : Outgoing.Fan.{u + 1} (ULift.{u + 1} (Fin s.k)) where
  X := (C s.center).Carrier
  Y i := (C (s.branch i)).Carrier
  F := s.F
  A := s.A
  B := s.B
  aa := s.aa
  bb := s.bb
  comm := s.comm
  p := (C s.center).p
  surj := (C s.center).surj
  hc := (C s.center).hc
  unequal := (C s.center).unequal

instance OutgoingSpec.small_toFan_X {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : OutgoingSpec C) : Small.{u} s.toFan.X :=
  (C s.center).small

instance OutgoingSpec.small_toFan_Y {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : OutgoingSpec C) (i : ULift.{u + 1} (Fin s.k)) : Small.{u} (s.toFan.Y i) :=
  (C (s.branch i)).small

noncomputable def OutgoingSpec.middleObj {S : Type (u + 1)} {C : S → ChunkObj.{u}}
    (s : OutgoingSpec C) : ChunkObj.{u} where
  Carrier := s.toFan.output.Z smallArities.{u}
  p := s.toFan.smallFactored.p
  surj := s.toFan.smallFactored.surj
  hc := s.toFan.smallFactored.hc
  unequal := s.toFan.smallFactored.unequal

instance small_outgoingSpec {S : Type (u + 1)} [Small.{u} S] (C : S → ChunkObj.{u}) :
    Small.{u} (OutgoingSpec C) := by
  let Pack :=
    Σ (k : ℕ) (center : S) (branch : ULift.{u + 1} (Fin k) → S),
      (∀ i, (C center).Carrier ⥤ (C (branch i)).Carrier) ×
      ((C center).Carrier ⥤ (C center).Carrier) ×
      (∀ i, (C (branch i)).Carrier ⥤ (C (branch i)).Carrier)
  refine small_of_injective (β := Pack)
    (f := fun s ↦ ⟨s.k, s.center, s.branch, s.F, s.A, s.B⟩) ?_
  rintro ⟨k₁, c₁, b₁, F₁, A₁, B₁, _, _, _⟩ ⟨k₂, c₂, b₂, F₂, A₂, B₂, _, _, _⟩ h
  have hk : k₁ = k₂ := (Sigma.mk.inj h).1
  subst hk
  have h1 := eq_of_heq (Sigma.mk.inj h).2
  have hc : c₁ = c₂ := (Sigma.mk.inj h1).1
  subst hc
  have h2 := eq_of_heq (Sigma.mk.inj h1).2
  have hb : b₁ = b₂ := (Sigma.mk.inj h2).1
  subst hb
  obtain ⟨hF, h3⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h2).2)
  obtain ⟨hA, hB⟩ := Prod.mk.inj h3
  subst hF hA hB
  rfl

/-- Simultaneous stage-by-stage closure of `{seedW}` under all finite incoming and outgoing fans,
defined directly by `Nat.rec` so stage indices reduce in the kernel. -/
noncomputable abbrev stageFamily (n : ℕ) : Σ S : Type (u + 1), S → ChunkObj.{u} :=
  Nat.rec
    (motive := fun _ ↦ Σ S : Type (u + 1), S → ChunkObj.{u})
    ⟨PUnit.{u + 2}, fun _ ↦ seedW.{u}⟩
    (fun _ prev ↦
      ⟨prev.1 ⊕ IncomingSpec prev.2 ⊕ OutgoingSpec prev.2,
        Sum.elim prev.2 (Sum.elim IncomingSpec.middleObj OutgoingSpec.middleObj)⟩)
    n

noncomputable abbrev StageIndex (n : ℕ) : Type (u + 1) := (stageFamily.{u} n).1

noncomputable abbrev stageObj (n : ℕ) : StageIndex.{u} n → ChunkObj.{u} := (stageFamily.{u} n).2

instance small_stageIndex : ∀ n : ℕ, Small.{u} (StageIndex.{u} n)
  | 0 => inferInstanceAs (Small.{u} PUnit.{u + 2})
  | n + 1 => by
    have : Small.{u} (StageIndex.{u} n) := small_stageIndex n
    exact inferInstanceAs
      (Small.{u} (StageIndex.{u} n ⊕ IncomingSpec (stageObj n) ⊕ OutgoingSpec (stageObj n)))

/-- Countable union of all stages of the seed closure. -/
noncomputable abbrev ClosureIndex : Type (u + 1) := Σ n : ℕ, StageIndex.{u} n

noncomputable def closureObj (idx : ClosureIndex.{u}) : ChunkObj.{u} :=
  stageObj idx.1 idx.2

instance small_closureIndex : Small.{u} ClosureIndex.{u} := inferInstance

def seedIndex : ClosureIndex.{u} := ⟨0, PUnit.unit⟩

theorem closureObj_seed : closureObj seedIndex.{u} = seedW.{u} := rfl

def stageStep {n : ℕ} (s : StageIndex.{u} n) : StageIndex.{u} (n + 1) := Sum.inl s

theorem stageObj_step {n : ℕ} (s : StageIndex.{u} n) :
    stageObj (n + 1) (stageStep s) = stageObj n s := rfl

def stageLift : ∀ {m N : ℕ}, m ≤ N → StageIndex.{u} m → StageIndex.{u} N
  | _, 0, h, s => by
    cases Nat.eq_zero_of_le_zero h
    exact s
  | m, N + 1, h, s =>
    if hm : m = N + 1 then hm ▸ s
    else stageStep (stageLift (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hm)) s)

theorem stageObj_lift : ∀ {m N : ℕ} (h : m ≤ N) (s : StageIndex.{u} m),
    stageObj N (stageLift h s) = stageObj m s
  | _, 0, h, s => by
    cases Nat.eq_zero_of_le_zero h
    rfl
  | m, N + 1, h, s => by
    unfold stageLift
    split
    · rename_i hm
      subst hm
      rfl
    · rename_i hm
      exact (stageObj_step _).trans
        (stageObj_lift (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hm)) s)

def maxStage : ∀ {k : ℕ}, ℕ → (Fin k → ℕ) → ℕ
  | 0, acc, _ => acc
  | _ + 1, acc, f => max (f 0) (maxStage acc (fun i ↦ f i.succ))

theorem le_maxStage_init : ∀ {k : ℕ} (acc : ℕ) (f : Fin k → ℕ),
    acc ≤ maxStage acc f
  | 0, _, _ => Nat.le_refl _
  | _ + 1, acc, f => Nat.le_trans (le_maxStage_init acc (fun i ↦ f i.succ)) (Nat.le_max_right _ _)

theorem le_maxStage_apply : ∀ {k : ℕ} (acc : ℕ) (f : Fin k → ℕ) (i : Fin k),
    f i ≤ maxStage acc f
  | 0, _, _, i => i.elim0
  | _ + 1, acc, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact Nat.le_max_left _ _
    · intro j
      exact Nat.le_trans (le_maxStage_apply acc (fun l ↦ f l.succ) j) (Nat.le_max_right _ _)

/-- Closure of `ClosureIndex` under arbitrary finite incoming fans (both ambient and projective):
the padded middle computed with `smallArities` already belongs to `ClosureIndex`. -/
theorem closure_incoming (s : IncomingSpec (closureObj.{u})) :
    ∃ idx : ClosureIndex.{u}, closureObj idx = s.middleObj := by
  let N := maxStage s.center.1 (fun i ↦ (s.branch ⟨i⟩).1)
  let c' : StageIndex.{u} N := stageLift (le_maxStage_init s.center.1 _) s.center.2
  let b' (i : ULift.{u + 1} (Fin s.k)) : StageIndex.{u} N :=
    stageLift (le_maxStage_apply s.center.1 (fun j ↦ (s.branch ⟨j⟩).1) i.down) (s.branch i).2
  have hc' : stageObj N c' = closureObj s.center := stageObj_lift _ _
  have hb' : ∀ i, stageObj N (b' i) = closureObj (s.branch i) := fun i ↦ stageObj_lift _ _
  let B₀ (i : ULift.{u + 1} (Fin s.k)) := stageObj N (b' i)
  have eB : B₀ = fun i ↦ closureObj (s.branch i) := funext hb'
  rcases s with ⟨k, center, branch, F, A, B, aa, bb, comm⟩
  dsimp only at N c' b' hc' B₀ eB
  have aux : ∀ (C₁ : ChunkObj.{u}) (B₁ : ULift.{u + 1} (Fin k) → ChunkObj.{u})
      (_ : stageObj N c' = C₁) (_ : B₀ = B₁)
      (F₀ : ∀ i, (B₁ i).Carrier ⥤ C₁.Carrier)
      (A₀ : ∀ i, (B₁ i).Carrier ⥤ (B₁ i).Carrier)
      (B₂ : C₁.Carrier ⥤ C₁.Carrier)
      (aa₀ : ∀ i, A₀ i ⋙ A₀ i = 𝟭 _) (bb₀ : B₂ ⋙ B₂ = 𝟭 _)
      (comm₀ : ∀ i, A₀ i ⋙ F₀ i = F₀ i ⋙ B₂),
      ∃ idx : ClosureIndex.{u},
        closureObj idx =
          (IncomingSpec.mk
            (C := fun p : PUnit.{u + 2} ⊕ ULift.{u + 1} (Fin k) ↦ Sum.elim (fun _ ↦ C₁) B₁ p)
            k (.inl PUnit.unit) Sum.inr F₀ A₀ B₂ aa₀ bb₀ comm₀).middleObj := by
    intro C₁ B₁ eC eB₁ F₀ A₀ B₂ aa₀ bb₀ comm₀
    subst eC eB₁
    let spec : IncomingSpec (stageObj N) := ⟨k, c', b', F₀, A₀, B₂, aa₀, bb₀, comm₀⟩
    exact ⟨⟨N + 1, Sum.inr (Sum.inl spec)⟩, rfl⟩
  obtain ⟨idx, hidx⟩ := aux (closureObj center) (fun i ↦ closureObj (branch i))
    hc' eB F A B aa bb comm
  exact ⟨idx, hidx⟩

/-- Closure of `ClosureIndex` under arbitrary finite outgoing fans (both ambient and projective):
the padded middle computed with `smallArities` already belongs to `ClosureIndex`. -/
theorem closure_outgoing (s : OutgoingSpec (closureObj.{u})) :
    ∃ idx : ClosureIndex.{u}, closureObj idx = s.middleObj := by
  let N := maxStage s.center.1 (fun i ↦ (s.branch ⟨i⟩).1)
  let c' : StageIndex.{u} N := stageLift (le_maxStage_init s.center.1 _) s.center.2
  let b' (i : ULift.{u + 1} (Fin s.k)) : StageIndex.{u} N :=
    stageLift (le_maxStage_apply s.center.1 (fun j ↦ (s.branch ⟨j⟩).1) i.down) (s.branch i).2
  have hc' : stageObj N c' = closureObj s.center := stageObj_lift _ _
  have hb' : ∀ i, stageObj N (b' i) = closureObj (s.branch i) := fun i ↦ stageObj_lift _ _
  let B₀ (i : ULift.{u + 1} (Fin s.k)) := stageObj N (b' i)
  have eB : B₀ = fun i ↦ closureObj (s.branch i) := funext hb'
  rcases s with ⟨k, center, branch, F, A, B, aa, bb, comm⟩
  dsimp only at N c' b' hc' B₀ eB
  have aux : ∀ (C₁ : ChunkObj.{u}) (B₁ : ULift.{u + 1} (Fin k) → ChunkObj.{u})
      (_ : stageObj N c' = C₁) (_ : B₀ = B₁)
      (F₀ : ∀ i, C₁.Carrier ⥤ (B₁ i).Carrier)
      (A₀ : C₁.Carrier ⥤ C₁.Carrier)
      (B₂ : ∀ i, (B₁ i).Carrier ⥤ (B₁ i).Carrier)
      (aa₀ : A₀ ⋙ A₀ = 𝟭 _) (bb₀ : ∀ i, B₂ i ⋙ B₂ i = 𝟭 _)
      (comm₀ : ∀ i, A₀ ⋙ F₀ i = F₀ i ⋙ B₂ i),
      ∃ idx : ClosureIndex.{u},
        closureObj idx =
          (OutgoingSpec.mk
            (C := fun p : PUnit.{u + 2} ⊕ ULift.{u + 1} (Fin k) ↦ Sum.elim (fun _ ↦ C₁) B₁ p)
            k (.inl PUnit.unit) Sum.inr F₀ A₀ B₂ aa₀ bb₀ comm₀).middleObj := by
    intro C₁ B₁ eC eB₁ F₀ A₀ B₂ aa₀ bb₀ comm₀
    subst eC eB₁
    let spec : OutgoingSpec (stageObj N) := ⟨k, c', b', F₀, A₀, B₂, aa₀, bb₀, comm₀⟩
    exact ⟨⟨N + 1, Sum.inr (Sum.inr spec)⟩, rfl⟩
  obtain ⟨idx, hidx⟩ := aux (closureObj center) (fun i ↦ closureObj (branch i))
    hc' eB F A B aa bb comm
  exact ⟨idx, hidx⟩

end CountableClosure

section Moving

open W

/-- Lifted moving C₂ generator on `SeedWCarrier`. -/
def movingSeed : SeedWCarrier.{0} ⥤ SeedWCarrier.{0} where
  obj x := ⟨moving.obj x.down⟩
  map f := ⟨moving.map f.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem movingSeed_sq : movingSeed ⋙ movingSeed = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun x ↦ congrArg ULift.up (move_sq x.down))
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Stage-1 incoming fan specification (two branches `{movingSeed, 𝟭}` into `seedW`). -/
noncomputable def stage1IncomingSpec : IncomingSpec (stageObj.{0} 0) where
  k := 2
  center := PUnit.unit
  branch _ := PUnit.unit
  F i := if i.down.val == 1 then movingSeed else 𝟭 SeedWCarrier.{0}
  A _ := movingSeed
  B := movingSeed
  aa _ := movingSeed_sq
  bb := movingSeed_sq
  comm i := by
    cases h : (i.down.val == 1) <;> rfl

noncomputable def stage1Idx : ClosureIndex.{0} := ⟨1, Sum.inr (Sum.inl stage1IncomingSpec)⟩

noncomputable def stage1Action :
    stage1IncomingSpec.middleObj.Carrier ⥤ stage1IncomingSpec.middleObj.Carrier :=
  Incoming.rotate (R := smallArities.{0}) stage1IncomingSpec.toFan.input.data

theorem stage1Action_sq : stage1Action ⋙ stage1Action = 𝟭 _ :=
  Incoming.rotate_sq _

/-- Stage-2 outgoing fan specification out of the stage-1 padded middle into `{stage1, seedW}`
with moving C₂ actions on all objects, reaching infinite beth cardinalities within `Small.{0}`. -/
noncomputable def stage2OutgoingSpec : OutgoingSpec (stageObj.{0} 1) where
  k := 2
  center := Sum.inr (Sum.inl stage1IncomingSpec)
  branch i := match i.down with
    | ⟨0, _⟩ => Sum.inr (Sum.inl stage1IncomingSpec)
    | ⟨_ + 1, _⟩ => Sum.inl PUnit.unit
  F i := match i.down with
    | ⟨0, _⟩ => 𝟭 _
    | ⟨_ + 1, _⟩ => stage1IncomingSpec.toFan.input.proj smallArities.{0}
  A := stage1Action
  B i := match i.down with
    | ⟨0, _⟩ => stage1Action
    | ⟨_ + 1, _⟩ => movingSeed
  aa := stage1Action_sq
  bb i := by
    rcases i with ⟨⟨_ | _, _⟩⟩
    · exact stage1Action_sq
    · exact movingSeed_sq
  comm i := by
    rcases i with ⟨⟨_ | _, _⟩⟩
    · rfl
    · exact (stage1IncomingSpec.toFan.actions smallArities.{0}).2.2

noncomputable def stage2Idx : ClosureIndex.{0} := ⟨2, Sum.inr (Sum.inr stage2OutgoingSpec)⟩

noncomputable def stage2Action :
    stage2OutgoingSpec.middleObj.Carrier ⥤ stage2OutgoingSpec.middleObj.Carrier :=
  stage2OutgoingSpec.toFan.output.rotate smallArities.{0}

theorem stage2Action_sq : stage2Action ⋙ stage2Action = 𝟭 _ :=
  stage2OutgoingSpec.toFan.output.rotate_sq smallArities.{0}

/-- Across two iterated stages (incoming coproduct fan followed by outgoing product fan) using the
single fixed `smallArities.{0}`, the resulting stage-2 object remains `Small.{0}` with two unequal
components, its strict C₂ generator moves objects nontrivially, and no categorical equivalence to
`W` can intertwine it with the coherent transposition. -/
example :
    Small.{0} ClosureIndex.{0} ∧
    Small.{0} (closureObj stage2Idx).Carrier ∧
    Unequal (closureObj stage2Idx).p ∧
    (∃ z : stage2OutgoingSpec.middleObj.Carrier, stage2Action.obj z ≠ z) ∧
    ∀ E : stage2OutgoingSpec.middleObj.Carrier ≌ W,
      ¬ Nonempty (stage2Action ⋙ E.functor ≅ E.functor ⋙ transposition.functor) := by
  refine ⟨inferInstance, inferInstance, (closureObj stage2Idx).unequal, ?_, ?_⟩
  · let x₀ : SeedWCarrier.{0} := ⟨pair false⟩
    let z₁ : stage1IncomingSpec.middleObj.Carrier :=
      (stage1IncomingSpec.toFan.leg smallArities.{0} ⟨⟨0, Nat.zero_lt_succ 1⟩⟩).obj x₀
    let z₂ : stage2OutgoingSpec.middleObj.Carrier :=
      (stage2OutgoingSpec.toFan.output.incl smallArities.{0}).obj z₁
    refine ⟨z₂, fun h ↦ ?_⟩
    have hproj1 : (stage1IncomingSpec.toFan.input.proj smallArities.{0}).obj
        ((stage2OutgoingSpec.toFan.output.retract smallArities.{0}).obj (stage2Action.obj z₂)) =
      (stage1IncomingSpec.toFan.input.proj smallArities.{0}).obj
        ((stage2OutgoingSpec.toFan.output.retract smallArities.{0}).obj z₂) :=
      congrArg (fun u ↦ (stage1IncomingSpec.toFan.input.proj smallArities.{0}).obj
        ((stage2OutgoingSpec.toFan.output.retract smallArities.{0}).obj u)) h
    change (ULift.up (pair true) : SeedWCarrier.{0}) = ULift.up (pair false) at hproj1
    have hp := congrArg ULift.down hproj1
    cases hp
  · intro E
    exact no_equivariant_equivalence_of_groupoid
      stage2OutgoingSpec.middleObj.surj stage2OutgoingSpec.middleObj.hc
      stage2OutgoingSpec.middleObj.unequal stage2Action stage2Action_sq E

end Moving

end HigherToposTheory.Examples.UnequalComponents.Padding
