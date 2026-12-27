module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.WellPowered
import Mathlib.Order.Zorn

/-! # Coherent lifting along monomorphisms using effective unions -/

@[expose] public section

open CategoryTheory Limits MorphismProperty

namespace HigherToposTheory

universe w u'

noncomputable section

variable {D : Type u'} [Category.{w} D]

private structure PartialMonoLift {A B E T : D} (i : A ⟶ B) [Mono i]
    (p : E ⟶ T) (u : A ⟶ E) (v : B ⟶ T) where
  carrier : Subobject B
  contains : Subobject.mk i ≤ carrier
  map : (carrier : D) ⟶ E
  over : map ≫ p = carrier.arrow ≫ v
  under : Subobject.ofMkLE i carrier contains ≫ map = u

variable {A B E T : D} {i : A ⟶ B} [Mono i] {p : E ⟶ T} {u : A ⟶ E} {v : B ⟶ T}

private instance : PartialOrder (PartialMonoLift i p u v) where
  le x y := ∃ h : x.carrier ≤ y.carrier, Subobject.ofLE x.carrier y.carrier h ≫ y.map = x.map
  le_refl x := ⟨le_rfl, by simp [Subobject.ofLE]⟩
  le_trans x y z := by
    rintro ⟨hxy, e₁⟩ ⟨hyz, e₂⟩
    refine ⟨hxy.trans hyz, ?_⟩
    rw [← Subobject.ofLE_comp_ofLE _ _ _ hxy hyz, Category.assoc, e₂, e₁]
  le_antisymm := by
    rintro ⟨S, hs, s, hsp, hsu⟩ ⟨T, ht, t, htp, htu⟩ ⟨hst, e⟩ ⟨hts, _⟩
    have he : S = T := le_antisymm hst hts
    subst T
    have hst' : t = s := by simpa [Subobject.ofLE] using e
    subst t
    rfl

private instance [WellPowered.{w} D] : Small.{w} (PartialMonoLift i p u v) :=
  small_of_injective (f := fun x ↦
    (⟨x.carrier, x.map⟩ : Σ S : Subobject B, (S : D) ⟶ E)) (by
    rintro ⟨S, hs, s, hsp, hsu⟩ ⟨T, ht, t, htp, htu⟩ e
    obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 e
    cases he
    rfl)

private instance [WellPowered.{w} D] : PartialOrder (Shrink.{w} (PartialMonoLift i p u v)) :=
  PartialOrder.lift (equivShrink (PartialMonoLift i p u v)).symm
    (equivShrink (PartialMonoLift i p u v)).symm.injective

private def partialMonoLiftShrink [WellPowered.{w} D] :
    PartialMonoLift i p u v ≃o Shrink.{w} (PartialMonoLift i p u v) where
  toEquiv := equivShrink _
  map_rel_iff' {a b} := by
    let e := equivShrink (PartialMonoLift i p u v)
    change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b
    simp

private def partialMonoLiftOfSquare (sq : CommSq u i p v) : PartialMonoLift i p u v where
  carrier := Subobject.mk i
  contains := le_rfl
  map := (Subobject.underlyingIso i).hom ≫ u
  over := by rw [Category.assoc, sq.w, Subobject.underlyingIso_hom_comp_eq_mk_assoc]
  under := by simp [Subobject.ofMkLE, Subobject.ofLE]

private theorem partialMonoLift_chainBdd [WellPowered.{w} D] [HasColimitsOfSize.{w, w} D]
    (hChain : ∀ (J : Type w) [PartialOrder J] [Std.Total (α := J) (· ≤ ·)] [Nonempty J]
      (G : J ⥤ D) (c : Cocone G), (∀ j, Mono (c.ι.app j)) → Mono (colimit.desc G c))
    (K : Set (Shrink.{w} (PartialMonoLift i p u v)))
    (e : PartialMonoLift i p u v ≃o Shrink.{w} (PartialMonoLift i p u v))
    (hc : IsChain (· ≤ ·) K) (hK : K.Nonempty) : BddAbove K := by
  let : Nonempty K := hK.to_subtype
  let : Std.Total (α := K) (· ≤ ·) := ⟨fun x y ↦ hc.total x.2 y.2⟩
  let x (k : K) := e.symm k.1
  have ordered : Monotone (fun k : K ↦ (x k).carrier) := by
    intro j k h
    exact ((e.symm.monotone h : x j ≤ x k)).choose
  let F := ordered.functor ⋙ Subobject.underlying
  let α : F ⟶ (Functor.const K).obj B :=
    { app j := (x j).carrier.arrow
      naturality _ _ _ := by simp [F] }
  let b := colimit.desc F (Cocone.mk B α)
  have hb (j : K) : colimit.ι F j ≫ b = (x j).carrier.arrow := colimit.ι_desc _ _
  have : Mono b := hChain K F (Cocone.mk B α) (fun _ ↦ inferInstance)
  let m : Cocone F := Cocone.mk E
    { app j := (x j).map
      naturality j k f := by
        have h : x j ≤ x k := e.symm.monotone (leOfHom f)
        change Subobject.ofLE (x j).carrier (x k).carrier h.choose ≫ (x k).map =
          (x j).map ≫ 𝟙 E
        exact h.choose_spec.trans (Category.comp_id _).symm }
  let d := colimit.desc F m
  have hd (j : K) : colimit.ι F j ≫ d = (x j).map := colimit.ι_desc _ _
  have hdOver : d ≫ p = b ≫ v := colimit.hom_ext fun j ↦ by
    rw [← Category.assoc, ← Category.assoc, hd, hb, (x j).over]
  have le_b (j : K) : (x j).carrier ≤ Subobject.mk b :=
    Subobject.le_mk_of_comm (colimit.ι F j) (hb j)
  obtain ⟨j₀⟩ := ‹Nonempty K›
  have hi : Subobject.mk i ≤ Subobject.mk b := (x j₀).contains.trans (le_b j₀)
  have hdLe (j : K) : Subobject.ofLE (x j).carrier (Subobject.mk b) (le_b j) ≫
      (Subobject.underlyingIso b).hom = colimit.ι F j := by
    rw [← cancel_mono b, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      Subobject.ofLE_arrow, hb]
  let y : PartialMonoLift i p u v :=
    ⟨Subobject.mk b, hi, (Subobject.underlyingIso b).hom ≫ d, by
      rw [Category.assoc, hdOver, Subobject.underlyingIso_hom_comp_eq_mk_assoc], by
      change Subobject.ofMkLE i (Subobject.mk b) hi ≫ (Subobject.underlyingIso b).hom ≫ d = u
      rw [← Subobject.ofMkLE_comp_ofLE i (x j₀).carrier _ (x j₀).contains (le_b j₀),
        Category.assoc, ← Category.assoc (Subobject.ofLE _ _ _), hdLe, hd, (x j₀).under]⟩
  refine ⟨e y, fun j hj ↦ e.symm.le_iff_le.mp ?_⟩
  change x ⟨j, hj⟩ ≤ e.symm (e y)
  rw [OrderIso.symm_apply_apply]
  refine ⟨le_b ⟨j, hj⟩, ?_⟩
  change Subobject.ofLE _ _ _ ≫ (Subobject.underlyingIso b).hom ≫ d = _
  rw [← Category.assoc, hdLe, hd]

private theorem partialMonoLift_attach [HasPullbacks D] [HasPushouts D]
    (x : PartialMonoLift i p u v) {S : D} (t : S ⟶ B) [Mono t]
    (hUnion : Mono (pushout.desc x.carrier.arrow t pullback.condition))
    (hRight : HasLiftingProperty (pullback.snd x.carrier.arrow t) p) :
    ∃ y : PartialMonoLift i p u v, x ≤ y ∧ Subobject.mk t ≤ y.carrier := by
  let f := x.carrier.arrow
  let l := pullback.fst f t
  let r := pullback.snd f t
  let k := pushout.desc f t pullback.condition
  let : Mono k := hUnion
  let : HasLiftingProperty r p := hRight
  let sq : CommSq (l ≫ x.map) r p (t ≫ v) := ⟨by
    rw [Category.assoc, x.over, ← Category.assoc, pullback.condition, Category.assoc]⟩
  let d := pushout.desc x.map sq.lift sq.fac_left.symm
  have kinl : pushout.inl l r ≫ k = f := pushout.inl_desc _ _ _
  have kinr : pushout.inr l r ≫ k = t := pushout.inr_desc _ _ _
  have dinl : pushout.inl l r ≫ d = x.map := pushout.inl_desc _ _ _
  have dinr : pushout.inr l r ≫ d = sq.lift := pushout.inr_desc _ _ _
  have d_over : d ≫ p = k ≫ v := pushout.hom_ext
    (by rw [← Category.assoc, ← Category.assoc, dinl, kinl, x.over])
    (by rw [← Category.assoc, ← Category.assoc, dinr, kinr, sq.fac_right])
  have old_le : x.carrier ≤ Subobject.mk k := Subobject.le_mk_of_comm (pushout.inl l r) kinl
  have old_map : Subobject.ofLE x.carrier (Subobject.mk k) old_le ≫
      (Subobject.underlyingIso k).hom = pushout.inl l r := by
    rw [← cancel_mono k, Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      Subobject.ofLE_arrow]
    exact kinl.symm
  have hi : Subobject.mk i ≤ Subobject.mk k := x.contains.trans old_le
  let y : PartialMonoLift i p u v :=
    ⟨Subobject.mk k, hi, (Subobject.underlyingIso k).hom ≫ d, by
      rw [Category.assoc, d_over, Subobject.underlyingIso_hom_comp_eq_mk_assoc], by
      rw [← Subobject.ofMkLE_comp_ofLE i x.carrier _ x.contains old_le,
        Category.assoc, ← Category.assoc (Subobject.ofLE _ _ _), old_map]
      simpa [d] using x.under⟩
  refine ⟨y, ⟨old_le, ?_⟩, Subobject.mk_le_mk_of_comm (pushout.inr l r) kinr⟩
  change Subobject.ofLE _ _ _ ≫ (Subobject.underlyingIso k).hom ≫ d = x.map
  rw [← Category.assoc, old_map]
  exact dinl

/-- Binary effective unions extend a partial lift. At a limit it is enough that
a nonempty chain of subobjects has a monomorphic colimit leg to its fixed ambient object. -/
theorem hasLiftingProperty_mono_of_effectiveUnions_of_chainColimits [HasPullbacks D] [HasPushouts D]
    [WellPowered.{w} D] [HasColimitsOfSize.{w, w} D]
    (P : ObjectProperty D) (p : E ⟶ T)
    (hChain : ∀ (J : Type w) [PartialOrder J] [Std.Total (α := J) (· ≤ ·)] [Nonempty J]
      (G : J ⥤ D) (c : Cocone G), (∀ j, Mono (c.ι.app j)) → Mono (colimit.desc G c))
    (hUnion : ∀ {U V W : D} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g],
      Mono (pushout.desc f g pullback.condition))
    (hDetect : ∀ {W : D} (S : Subobject W), S ≠ ⊤ →
      ∃ (V : D) (t : V ⟶ W) (_ : Mono t), P V ∧ ¬ Subobject.mk t ≤ S)
    (hLift : ∀ {U V : D} (f : U ⟶ V) [Mono f], P V → HasLiftingProperty f p)
    (i : A ⟶ B) [Mono i] : HasLiftingProperty i p := by
  constructor
  intro u v sq
  let e : PartialMonoLift i p u v ≃o Shrink.{w} (PartialMonoLift i p u v) := partialMonoLiftShrink
  let : Nonempty (Shrink.{w} (PartialMonoLift i p u v)) := ⟨e (partialMonoLiftOfSquare sq)⟩
  obtain ⟨z, hz⟩ := zorn_le_nonempty fun K hc hK ↦ partialMonoLift_chainBdd hChain K e hc hK
  let x := e.symm z
  have hx : x.carrier = ⊤ := by
    by_contra h
    obtain ⟨V, t, hMono, hP, hNot⟩ := hDetect x.carrier h
    let : Mono t := hMono
    obtain ⟨y, hxy, hty⟩ := partialMonoLift_attach x t (hUnion _ _)
      (hLift (pullback.snd x.carrier.arrow t) hP)
    have hzy : z ≤ e y := by simpa [x] using e.monotone hxy
    have hyz : e y ≤ z := hz hzy
    have hyx : y ≤ x := by simpa [x] using e.symm.monotone hyz
    exact hNot (hty.trans hyx.choose)
  let : IsIso x.carrier.arrow := (Subobject.isIso_arrow_iff_eq_top _).2 hx
  refine ⟨⟨inv x.carrier.arrow ≫ x.map, ?_, ?_⟩⟩
  · have hi : i ≫ inv x.carrier.arrow = Subobject.ofMkLE i x.carrier x.contains := by
      rw [← cancel_mono x.carrier.arrow, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        Subobject.ofMkLE_arrow]
    rw [← Category.assoc, hi, x.under]
  · rw [Category.assoc, x.over, IsIso.inv_hom_id_assoc]

/-- Filtered-colimit stability of monomorphisms supplies the comparison for a nonempty
chain of subobjects of a fixed object. -/
theorem mono_colimit_desc_of_filtered_chain [HasColimitsOfSize.{w, w} D]
    [(monomorphisms D).IsStableUnderFilteredColimits.{w, w}]
    (J : Type w) [PartialOrder J] [Std.Total (α := J) (· ≤ ·)] [Nonempty J]
    (G : J ⥤ D) (c : Cocone G) (hc : ∀ j, Mono (c.ι.app j)) : Mono (colimit.desc G c) := by
  let : IsDirectedOrder J := ⟨fun x y ↦ by
    rcases total_of (· ≤ ·) x y with h | h
    · exact ⟨y, h, le_rfl⟩
    · exact ⟨x, le_rfl, h⟩⟩
  let : IsConnected J := IsFiltered.isConnected J
  exact IsStableUnderColimitsOfShape.condition (W := monomorphisms D)
    _ _ _ _ (colimit.isColimit G) (isColimitConstCocone J c.pt) c.ι hc
    (colimit.desc G c) (fun _ ↦ by simp)

/-- Coherent extension of partial lifts along arbitrary monomorphisms when
monomorphisms are stable under filtered colimits. -/
theorem hasLiftingProperty_mono_of_effectiveUnions [HasPullbacks D] [HasPushouts D]
    [WellPowered.{w} D] [HasColimitsOfSize.{w, w} D]
    [(monomorphisms D).IsStableUnderFilteredColimits.{w, w}]
    (P : ObjectProperty D) (p : E ⟶ T)
    (hUnion : ∀ {U V W : D} (f : U ⟶ W) (g : V ⟶ W) [Mono f] [Mono g],
      Mono (pushout.desc f g pullback.condition))
    (hDetect : ∀ {W : D} (S : Subobject W), S ≠ ⊤ →
      ∃ (V : D) (t : V ⟶ W) (_ : Mono t), P V ∧ ¬ Subobject.mk t ≤ S)
    (hLift : ∀ {U V : D} (f : U ⟶ V) [Mono f], P V → HasLiftingProperty f p)
    (i : A ⟶ B) [Mono i] : HasLiftingProperty i p :=
  hasLiftingProperty_mono_of_effectiveUnions_of_chainColimits P p
    mono_colimit_desc_of_filtered_chain hUnion hDetect hLift i

end

end HigherToposTheory
