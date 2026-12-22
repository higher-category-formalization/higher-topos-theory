module

public import HigherToposTheory.Chapter5.CofinalLinearOrderGluing
public import LeanFormalizations.Quasicategories.PosetNerveSubsets

import all HigherToposTheory.Chapter5.CofinalLinearOrderGluing
import all LeanFormalizations.Quasicategories.PosetNerveSubsets
import Mathlib.Order.Zorn

/-!
# Diagrams on a well-ordered set, built one element at a time

Let `J` be a well-ordered set. A diagram on the nerve of `J` can be constructed by transfinite
recursion: it is enough to extend every diagram on `{i | i < j}` that satisfies the prescribed
conditions to a diagram on `{i | i ≤ j}` that satisfies them too. No uniqueness of the extensions
is needed, since Zorn's lemma chooses a maximal compatible family.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (nerveSubsetInclusion)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {J : Type u} [PartialOrder J]

/-- The map of nerves given by an inclusion of subsets of a partially ordered set. -/
@[expose] def nerveSubsetMap {S T : Set J} (h : S ⊆ T) : nerve S ⟶ nerve T :=
  nerveMap (show Monotone (Set.inclusion h) from fun _ _ e ↦ e).functor

@[reassoc (attr := simp)]
theorem nerveSubsetMap_comp {S T U : Set J} (h : S ⊆ T) (k : T ⊆ U) :
    nerveSubsetMap h ≫ nerveSubsetMap k = nerveSubsetMap (h.trans k) :=
  rfl

@[reassoc (attr := simp)]
theorem nerveSubsetMap_nerveSubsetInclusion {S T : Set J} (h : S ⊆ T) :
    nerveSubsetMap h ≫ nerveSubsetInclusion T = nerveSubsetInclusion S := by
  unfold nerveSubsetInclusion
  rfl

@[simp]
theorem nerveSubsetMap_refl (S : Set J) : nerveSubsetMap (Set.Subset.refl S) = 𝟙 (nerve S) :=
  rfl

/-- A simplex of the nerve of `T` whose vertices lie in the subset `S`, as a simplex of the nerve
of `S`. -/
private def corestrict {S T : Set J} {d : SimplexCategoryᵒᵖ} (x : (nerve T).obj d)
    (hx : ∀ i, (x.obj i).val ∈ S) : (nerve S).obj d :=
  (show Monotone fun i ↦ (⟨(x.obj i).val, hx i⟩ : S) from
    fun _ _ h ↦ leOfHom (x.map (homOfLE h))).functor

private theorem corestrict_app {S T : Set J} (h : S ⊆ T) {d : SimplexCategoryᵒᵖ}
    (x : (nerve T).obj d) (hx : ∀ i, (x.obj i).val ∈ S) :
    (nerveSubsetMap h).app d (corestrict x hx) = x :=
  rfl

section Zorn

variable {E : SSet.{u}} (R : ∀ j : J, (nerve (Set.Iic j) ⟶ E) → Prop)

/-- A diagram on a lower set that satisfies the conditions `R`. -/
private structure Stage where
  domain : Set J
  lower : IsLowerSet domain
  map : nerve domain ⟶ E
  good (j : J) (hj : j ∈ domain) :
    R j (nerveSubsetMap (fun _ hi ↦ lower hi hj : Set.Iic j ⊆ domain) ≫ map)

namespace Stage

variable {R}

private instance : Preorder (Stage R) where
  le s t := ∃ h : s.domain ⊆ t.domain, nerveSubsetMap h ≫ t.map = s.map
  le_refl s := ⟨subset_rfl, by simp⟩
  le_trans s t u := by
    rintro ⟨h, hst⟩ ⟨k, htu⟩
    exact ⟨h.trans k, by rw [← nerveSubsetMap_comp h k, Category.assoc, htu, hst]⟩

private theorem app_eq {s t : Stage R} (h : s ≤ t) {S : Set J} {d : SimplexCategoryᵒᵖ}
    (x : (nerve S).obj d) (hx : ∀ i, (x.obj i).val ∈ s.domain) :
    s.map.app d (corestrict x hx) = t.map.app d (corestrict x fun i ↦ h.choose (hx i)) := by
  obtain ⟨k, hk⟩ := h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hk d) (corestrict x hx)).symm

private theorem bddAbove_of_isChain (c : Set (Stage R)) (hc : IsChain (· ≤ ·) c) :
    BddAbove c := by
  classical
  let D : Set J := {a | ∃ s ∈ c, a ∈ s.domain}
  have hsub {s : Stage R} (hs : s ∈ c) : s.domain ⊆ D := fun a ha ↦ ⟨s, hs, ha⟩
  have hpick {d : SimplexCategoryᵒᵖ} (x : (nerve D).obj d) :
      ∃ s ∈ c, ∀ i, (x.obj i).val ∈ s.domain := by
    obtain ⟨s, hs, hl⟩ := (x.obj (Fin.last _)).property
    exact ⟨s, hs, fun i ↦ s.lower (leOfHom (x.map (homOfLE (Fin.le_last i)))) hl⟩
  have agree {d : SimplexCategoryᵒᵖ} (x : (nerve D).obj d) {s t : Stage R} (hs : s ∈ c)
      (ht : t ∈ c) (hxs : ∀ i, (x.obj i).val ∈ s.domain) (hxt : ∀ i, (x.obj i).val ∈ t.domain) :
      s.map.app d (corestrict x hxs) = t.map.app d (corestrict x hxt) := by
    rcases hc.total hs ht with h | h
    · exact app_eq h x hxs
    · exact (app_eq h x hxt).symm
  let f : nerve D ⟶ E :=
    { app d := ↾fun x ↦ (hpick x).choose.map.app d (corestrict x (hpick x).choose_spec.2)
      naturality d e k := by
        apply ConcreteCategory.hom_ext
        intro x
        obtain ⟨hs, hxs⟩ := (hpick x).choose_spec
        obtain ⟨ht, hxt⟩ := (hpick ((nerve D).map k x)).choose_spec
        have hx' : ∀ i, (((nerve D).map k x).obj i).val ∈ (hpick x).choose.domain :=
          fun i ↦ hxs _
        change _ = E.map k ((hpick x).choose.map.app d (corestrict x hxs))
        rw [← NatTrans.naturality_apply]
        exact agree _ ht hs hxt hx' }
  have hf {s : Stage R} (hs : s ∈ c) : nerveSubsetMap (hsub hs) ≫ f = s.map := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact agree ((nerveSubsetMap (hsub hs)).app d x) (hpick _).choose_spec.1 hs
      (hpick _).choose_spec.2 fun i ↦ (x.obj i).property
  have hD : IsLowerSet D := fun a b hab ⟨s, hs, ha⟩ ↦ ⟨s, hs, s.lower hab ha⟩
  refine ⟨⟨D, hD, f, ?_⟩, fun s hs ↦ ⟨hsub hs, hf hs⟩⟩
  rintro j ⟨s, hs, hj⟩
  have h := s.good j hj
  rwa [← hf hs] at h

end Stage

end Zorn

/-- **Transfinite construction of diagrams.** Let `J` be a well-ordered set and let `R j` be a
condition on diagrams on `{i | i ≤ j}`. If every diagram on `{i | i < j}` whose restrictions
satisfy the conditions extends to a diagram on `{i | i ≤ j}` that satisfies the condition `R j`,
then there is a diagram on `J` all of whose restrictions satisfy the conditions. -/
theorem exists_nerve_hom_of_forall_exists_extension {J : Type u} [LinearOrder J] [WellFoundedLT J]
    {E : SSet.{u}} (R : ∀ j : J, (nerve (Set.Iic j) ⟶ E) → Prop)
    (step : ∀ (j : J) (D : nerve (Set.Iio j) ⟶ E),
      (∀ i (hi : i < j), R i (nerveSubsetMap
        (show Set.Iic i ⊆ Set.Iio j from fun _ hk ↦ lt_of_le_of_lt hk hi) ≫ D)) →
      ∃ D' : nerve (Set.Iic j) ⟶ E,
        nerveSubsetMap (Set.Iio_subset_Iic_self) ≫ D' = D ∧ R j D') :
    ∃ D : nerve J ⟶ E, ∀ j, R j (nerveSubsetInclusion (Set.Iic j) ≫ D) := by
  classical
  let : Nonempty (Stage R) := ⟨⟨∅, fun _ _ _ h ↦ h,
    { app d := ↾fun x ↦ ((x.obj 0).property : False).elim
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact ((x.obj 0).property : False).elim }, fun _ h ↦ h.elim⟩⟩
  obtain ⟨s, hs⟩ := zorn_le (Stage.bddAbove_of_isChain (R := R))
  have hall : s.domain = Set.univ := by
    by_contra hne
    obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min s.domainᶜ (Set.nonempty_compl.2 hne)
    have hIio : s.domain = Set.Iio j := by
      ext i
      refine ⟨fun hi ↦ lt_of_not_ge fun h ↦ hj (s.lower h hi), fun hi ↦ ?_⟩
      by_contra hi'
      exact hmin i hi' hi
    obtain ⟨dom, low, m, good⟩ := s
    change dom = _ at hIio
    subst hIio
    obtain ⟨D', hD', hR⟩ := step j m fun i hi ↦ good i hi
    let t : Stage R := ⟨Set.Iic j, IsLowerSet.Iic j, D', fun i hi ↦ by
      rcases lt_or_eq_of_le hi with h | rfl
      · have h' := good i h
        rwa [← hD'] at h'
      · exact hR⟩
    exact hj ((hs (show _ ≤ t from ⟨Set.Iio_subset_Iic_self, hD'⟩)).choose
      (le_refl j : j ∈ Set.Iic j))
  obtain ⟨dom, low, m, good⟩ := s
  change dom = _ at hall
  subst hall
  let k : nerve J ⟶ nerve (Set.univ : Set J) :=
    nerveMap (show Monotone fun j : J ↦ (⟨j, trivial⟩ : (Set.univ : Set J)) from
      fun _ _ h ↦ h).functor
  exact ⟨k ≫ m, fun j ↦ good j trivial⟩

/-- Two maps into the nerve of a partially ordered set are equal if they agree on vertices. -/
theorem nerve_hom_ext_of_vertices {A : Type u} [PartialOrder A] {X : SSet.{u}} {f g : X ⟶ nerve A}
    (h : ∀ x : X _⦋0⦌, (f.app (op ⦋0⦌) x).obj 0 = (g.app (op ⦋0⦌) x).obj 0) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  let v := SimplexCategory.const ⦋0⦌ d i
  have restrict (t : X ⟶ nerve A) :
      (t.app (op d) x).obj i = (t.app (op ⦋0⦌) (X.map v.op x)).obj 0 := by
    rw [NatTrans.naturality_apply]
    rfl
  rw [restrict f, restrict g, h]

/-- The simplex of the nerve of a partially ordered set given by a monotone sequence. -/
@[expose] def nerveOrderHom {A : Type u} [PartialOrder A] {n : ℕ} (f : Fin (n + 1) →o A) :
    (Δ[n] : SSet.{u}) ⟶ nerve A :=
  (stdSimplex.isoNerve n).hom ≫
    nerveMap (show Monotone fun i : ULift.{u} (Fin (n + 1)) ↦ f i.down from
      fun _ _ h ↦ f.monotone h).functor

@[reassoc]
theorem nerveOrderHom_nerveMap {A B : Type u} [PartialOrder A] [PartialOrder B] {n : ℕ}
    (f : Fin (n + 1) →o A) (g : A →o B) :
    nerveOrderHom f ≫ nerveMap g.monotone.functor = nerveOrderHom (g.comp f) :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

@[reassoc]
theorem δ_nerveOrderHom {A : Type u} [PartialOrder A] {n : ℕ} (i : Fin (n + 2))
    (f : Fin (n + 2) →o A) :
    stdSimplex.δ i ≫ nerveOrderHom f = nerveOrderHom (f.comp i.succAboveOrderEmb.toOrderHom) :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

/-- The edge `a ⟶ b` of the nerve of a partially ordered set. -/
@[expose] def nerveLEEdge {A : Type u} [PartialOrder A] {a b : A} (h : a ≤ b) :
    (Δ[1] : SSet.{u}) ⟶ nerve A :=
  nerveOrderHom ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The vertex `a` of the nerve of a partially ordered set, as a map from the point. -/
@[expose] def nerveLEVertex {A : Type u} [PartialOrder A] (a : A) : (Δ[0] : SSet.{u}) ⟶ nerve A :=
  nerveOrderHom ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩

theorem nerveLEVertex_eq_const {A : Type u} [PartialOrder A] (a : A) :
    nerveLEVertex a = SSet.const (ComposableArrows.mk₀ a) :=
  nerve_hom_ext_of_vertices fun _ ↦ rfl

@[reassoc]
theorem nerveLEVertex_nerveMap {A B : Type u} [PartialOrder A] [PartialOrder B] (a : A)
    (g : A →o B) : nerveLEVertex a ≫ nerveMap g.monotone.functor = nerveLEVertex (g a) :=
  nerveOrderHom_nerveMap _ _

@[reassoc]
theorem nerveLEEdge_nerveMap {A B : Type u} [PartialOrder A] [PartialOrder B] {a b : A}
    (h : a ≤ b) (g : A →o B) :
    nerveLEEdge h ≫ nerveMap g.monotone.functor = nerveLEEdge (g.monotone h) := by
  rw [nerveLEEdge, nerveOrderHom_nerveMap, nerveLEEdge]
  congr 1
  ext i
  fin_cases i <;> rfl

@[reassoc]
theorem δ_one_nerveLEEdge {A : Type u} [PartialOrder A] {a b : A} (h : a ≤ b) :
    stdSimplex.δ (1 : Fin 2) ≫ nerveLEEdge h = nerveLEVertex a := by
  rw [nerveLEEdge, δ_nerveOrderHom, nerveLEVertex]
  congr 1
  ext i
  fin_cases i
  rfl

@[reassoc]
theorem δ_zero_nerveLEEdge {A : Type u} [PartialOrder A] {a b : A} (h : a ≤ b) :
    stdSimplex.δ (0 : Fin 2) ≫ nerveLEEdge h = nerveLEVertex b := by
  rw [nerveLEEdge, δ_nerveOrderHom, nerveLEVertex]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem hom_ext_of_subsingleton {A : Type u} [PartialOrder A] [Subsingleton A]
    {E : SSet.{u}} (a : A) {f g : nerve A ⟶ E} (h : nerveLEVertex a ≫ f = nerveLEVertex a ≫ g) :
    f = g := by
  have hid : stdSimplex.isTerminalObj₀.from (nerve A) ≫ nerveLEVertex a = 𝟙 _ :=
    nerve_hom_ext_of_vertices fun _ ↦ Subsingleton.elim _ _
  rw [← Category.id_comp f, ← Category.id_comp g, ← hid, Category.assoc, Category.assoc, h]

set_option backward.isDefEq.respectTransparency false in
open CofinalLinearOrderGluing in
/-- Let `D` be a diagram on the nerve of a linearly ordered set `A` with greatest element, and let
`d` be an edge which starts at the value of `D` at the greatest element. Then `D` can be composed
with `d`: there is a diagram `D'` which agrees with `D` away from the greatest element, whose value
there is the end of `d`, and whose edges to the greatest element are composites with `d`. -/
theorem exists_nerve_hom_comp_edge {A : Type u} [LinearOrder A] [OrderTop A] {E : SSet.{u}}
    [E.Quasicategory] (D : nerve A ⟶ E) (d : (Δ[1] : SSet.{u}) ⟶ E)
    (hd : stdSimplex.δ (1 : Fin 2) ≫ d = nerveLEVertex (⊤ : A) ≫ D) :
    ∃ D' : nerve A ⟶ E,
      nerveSubsetInclusion (belowTop A) ≫ D' = nerveSubsetInclusion (belowTop A) ≫ D ∧
      nerveLEVertex (⊤ : A) ≫ D' = stdSimplex.δ (0 : Fin 2) ≫ d ∧
      ∀ a : A, a ≠ ⊤ → ∃ σ : (Δ[2] : SSet.{u}) ⟶ E,
        stdSimplex.δ (2 : Fin 3) ≫ σ = nerveLEEdge (le_top : a ≤ ⊤) ≫ D ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ = d ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = nerveLEEdge (le_top : a ≤ ⊤) ≫ D' := by
  classical
  let B : Set (WithTop A) := {((⊤ : A) : WithTop A)}
  have hB : B ⊆ belowTop (WithTop A) := by
    rintro _ rfl
    exact WithTop.coe_ne_top
  have hc : ∀ a : belowTop (WithTop A), ∃ b : B, a.val ≤ b.val := by
    rintro ⟨a, ha⟩
    obtain ⟨a', rfl⟩ := WithTop.ne_top_iff_exists.1 ha
    exact ⟨⟨_, rfl⟩, WithTop.coe_le_coe.2 le_top⟩
  let down : belowTop (WithTop A) →o A :=
    ⟨fun a ↦ a.val.untop a.property, fun a b h ↦ (WithTop.untop_le_untop_iff _ _).2 h⟩
  let χ : withTopVertices B →o ULift.{u} (Fin 2) :=
    ⟨fun a ↦ ⟨if a.val = ⊤ then 1 else 0⟩, fun a b h ↦ by
      change (if a.val = ⊤ then (1 : Fin 2) else 0) ≤ if b.val = ⊤ then 1 else 0
      by_cases ha : a.val = ⊤
      · rw [ite_eq_left ha, ite_eq_left (top_le_iff.1 (ha ▸ h))]
      · rw [ite_eq_right ha]
        exact Fin.zero_le _⟩
  let base : nerve (belowTop (WithTop A)) ⟶ E := nerveMap down.monotone.functor ≫ D
  let top : nerve (withTopVertices B) ⟶ E :=
    nerveMap χ.monotone.functor ≫ (stdSimplex.isoNerve 1).inv ≫ d
  let bB : B := ⟨_, rfl⟩
  have h : intoBase hB ≫ base = intoTop ≫ top := by
    have : Subsingleton B := ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
    apply hom_ext_of_subsingleton bB
    have e₁ : nerveLEVertex bB ≫ intoBase hB ≫ nerveMap down.monotone.functor =
        nerveLEVertex (⊤ : A) := nerve_hom_ext_of_vertices fun _ ↦ rfl
    have e₂ : nerveLEVertex bB ≫ intoTop ≫ nerveMap χ.monotone.functor =
        stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.isoNerve 1).hom := by
      refine nerve_hom_ext_of_vertices fun x ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i
      exact congrArg ULift.up (ite_eq_right WithTop.coe_ne_top)
    calc
      _ = (nerveLEVertex bB ≫ intoBase hB ≫ nerveMap down.monotone.functor) ≫ D := by
        simp only [base, Category.assoc]
      _ = stdSimplex.δ (1 : Fin 2) ≫ d := by rw [e₁, hd]
      _ = (nerveLEVertex bB ≫ intoTop ≫ nerveMap χ.monotone.functor) ≫
          (stdSimplex.isoNerve 1).inv ≫ d := by
        rw [e₂, Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by simp only [top, Category.assoc]
  let g : glued hB ⟶ E := pushout.desc base top h
  have := innerAnodyne_comparison hB hc _ (mem_innerFibrations (terminal.from E))
  obtain ⟨G, hG⟩ : ∃ G : nerve (WithTop A) ⟶ E, comparison hB ≫ G = g :=
    ⟨(CommSq.mk (terminal.hom_ext (g ≫ terminal.from E)
      (comparison hB ≫ terminal.from _))).lift, CommSq.fac_left _⟩
  have hGbase : baseInclusion ≫ G = base := by
    rw [← inl_comparison hB, Category.assoc, hG]
    exact pushout.inl_desc _ _ _
  have hGtop : topInclusion ≫ G = top := by
    rw [← inr_comparison hB, Category.assoc, hG]
    exact pushout.inr_desc _ _ _
  let ρ : A →o WithTop A :=
    ⟨fun a ↦ if a = ⊤ then ⊤ else (a : WithTop A), fun a b h ↦ by
      change (if a = ⊤ then (⊤ : WithTop A) else a) ≤ if b = ⊤ then (⊤ : WithTop A) else b
      by_cases hb : b = ⊤
      · rw [ite_eq_left hb]
        exact le_top
      · rw [ite_eq_right hb, ite_eq_right fun ha : a = ⊤ ↦ hb (top_le_iff.1 (ha ▸ h))]
        exact WithTop.coe_le_coe.2 h⟩
  have hρ (a : A) (ha : a ≠ ⊤) : ρ a = (a : WithTop A) := ite_eq_right ha
  have hρtop : ρ ⊤ = ⊤ := ite_eq_left rfl
  let l : A →o belowTop (WithTop A) :=
    ⟨fun a ↦ ⟨(a : WithTop A), WithTop.coe_ne_top⟩, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩
  have hl : nerveMap l.monotone.functor ≫ base = D := by
    have : nerveMap l.monotone.functor ≫ nerveMap down.monotone.functor = 𝟙 (nerve A) :=
      nerve_hom_ext_of_vertices fun _ ↦ rfl
    simp only [base, ← Category.assoc, this, Category.id_comp]
  have hlG : (nerveMap l.monotone.functor ≫ baseInclusion) ≫ G = D := by
    rw [Category.assoc, hGbase, hl]
  refine ⟨nerveMap ρ.monotone.functor ≫ G, ?_, ?_, ?_⟩
  · have e : nerveSubsetInclusion (belowTop A) ≫ nerveMap ρ.monotone.functor =
        nerveSubsetInclusion (belowTop A) ≫ nerveMap l.monotone.functor ≫ baseInclusion :=
      nerve_hom_ext_of_vertices fun x ↦ hρ _ (x.obj 0).property
    rw [← Category.assoc, e, Category.assoc, hlG]
  · have e₁ : nerveLEVertex (⊤ : A) ≫ nerveMap ρ.monotone.functor =
        nerveLEVertex (⟨⊤, Set.mem_insert _ _⟩ : withTopVertices B) ≫ topInclusion :=
      nerve_hom_ext_of_vertices fun _ ↦ hρtop
    have e₂ : nerveLEVertex (⟨⊤, Set.mem_insert _ _⟩ : withTopVertices B) ≫
        nerveMap χ.monotone.functor =
          stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.isoNerve 1).hom := by
      refine nerve_hom_ext_of_vertices fun x ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i
      exact congrArg ULift.up (ite_eq_left rfl)
    rw [← Category.assoc, e₁, Category.assoc, hGtop, ← Category.assoc, e₂, Category.assoc,
      Iso.hom_inv_id_assoc]
  · intro a ha
    let τ : Fin 3 →o WithTop A :=
      ⟨![(a : WithTop A), ((⊤ : A) : WithTop A), ⊤], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all⟩
    refine ⟨nerveOrderHom τ ≫ G, ?_, ?_, ?_⟩
    · rw [← Category.assoc, δ_nerveOrderHom, ← hlG, ← Category.assoc, ← Category.assoc,
        nerveLEEdge_nerveMap]
      congr 1
      refine nerve_hom_ext_of_vertices fun x ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i <;> rfl
    · have e : stdSimplex.δ (0 : Fin 3) ≫ nerveOrderHom τ =
          nerveLEEdge (show (⟨((⊤ : A) : WithTop A), Set.mem_insert_of_mem _ rfl⟩ :
            withTopVertices B) ≤ ⟨⊤, Set.mem_insert _ _⟩ from
              (le_top : ((⊤ : A) : WithTop A) ≤ ⊤)) ≫ topInclusion := by
        refine nerve_hom_ext_of_vertices fun x ↦ ?_
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
        fin_cases i <;> rfl
      have e' : nerveLEEdge (show (⟨((⊤ : A) : WithTop A), Set.mem_insert_of_mem _ rfl⟩ :
            withTopVertices B) ≤ ⟨⊤, Set.mem_insert _ _⟩ from
              (le_top : ((⊤ : A) : WithTop A) ≤ ⊤)) ≫ nerveMap χ.monotone.functor =
          (stdSimplex.isoNerve 1).hom := by
        refine nerve_hom_ext_of_vertices fun x ↦ ?_
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
        fin_cases i
        · exact congrArg ULift.up (ite_eq_right WithTop.coe_ne_top)
        · exact congrArg ULift.up (ite_eq_left rfl)
      rw [← Category.assoc, e, Category.assoc, hGtop, ← Category.assoc, e', Iso.hom_inv_id_assoc]
    · rw [← Category.assoc, ← Category.assoc]
      congr 1
      refine nerve_hom_ext_of_vertices fun x ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i
      · exact (hρ a ha).symm
      · exact hρtop.symm

open CofinalLinearOrderGluing in
/-- **Transfinite construction under a vertex.** Let `J` be a well-ordered set with least element
`⊥`, let `x₀` be an object of a quasicategory `E`, let `P` be a class of edges, and for every `j`
let `Q j` be a class of objects. Suppose that

* `P` contains the degenerate edge of `x₀`;
* every diagram on `{i | i < j}` with value `x₀` at `⊥`, all of whose edges out of `⊥` belong to
  `P`, extends to a cone whose edge from `⊥` to the cone point belongs to `P`;
* the target of every edge of `P` out of `x₀` has an edge to an object of `Q j`, composition with
  which preserves `P`.

Then there is a diagram on `J` with value `x₀` at `⊥`, all of whose edges out of `⊥` belong to `P`,
and whose value at every `j ≠ ⊥` belongs to `Q j`. -/
theorem exists_nerve_hom_of_cone_of_edge {J : Type u} [LinearOrder J] [WellFoundedLT J]
    [OrderBot J] {E : SSet.{u}} [E.Quasicategory] (x₀ : (Δ[0] : SSet.{u}) ⟶ E)
    (P : Set ((Δ[1] : SSet.{u}) ⟶ E)) (Q : J → Set ((Δ[0] : SSet.{u}) ⟶ E))
    (hid : stdSimplex.σ (0 : Fin 1) ≫ x₀ ∈ P)
    (hcone : ∀ (j : J) (hj : ⊥ < j) (D : nerve (Set.Iio j) ⟶ E),
      nerveLEVertex (⟨⊥, hj⟩ : Set.Iio j) ≫ D = x₀ →
      (∀ i : Set.Iio j, nerveLEEdge (show (⟨⊥, hj⟩ : Set.Iio j) ≤ i from bot_le (a := i.val)) ≫ D
        ∈ P) →
      ∃ D' : nerve (Set.Iic j) ⟶ E, nerveSubsetMap Set.Iio_subset_Iic_self ≫ D' = D ∧
        nerveLEEdge (le_top : (⟨⊥, bot_le⟩ : Set.Iic j) ≤ ⊤) ≫ D' ∈ P)
    (hstep : ∀ (j : J), ∀ e ∈ P, stdSimplex.δ (1 : Fin 2) ≫ e = x₀ →
      ∃ d : (Δ[1] : SSet.{u}) ⟶ E, stdSimplex.δ (1 : Fin 2) ≫ d = stdSimplex.δ (0 : Fin 2) ≫ e ∧
        stdSimplex.δ (0 : Fin 2) ≫ d ∈ Q j ∧
        ∀ σ : (Δ[2] : SSet.{u}) ⟶ E, stdSimplex.δ (2 : Fin 3) ≫ σ = e →
          stdSimplex.δ (0 : Fin 3) ≫ σ = d → stdSimplex.δ (1 : Fin 3) ≫ σ ∈ P) :
    ∃ D : nerve J ⟶ E, nerveLEVertex (⊥ : J) ≫ D = x₀ ∧
      ∀ j : J, nerveLEEdge (bot_le : ⊥ ≤ j) ≫ D ∈ P ∧ (⊥ < j → nerveLEVertex j ≫ D ∈ Q j) := by
  let R (j : J) (D : nerve (Set.Iic j) ⟶ E) : Prop :=
    nerveLEVertex (⟨⊥, bot_le⟩ : Set.Iic j) ≫ D = x₀ ∧
      nerveLEEdge (le_top : (⟨⊥, bot_le⟩ : Set.Iic j) ≤ ⊤) ≫ D ∈ P ∧
      (⊥ < j → nerveLEVertex (⊤ : Set.Iic j) ≫ D ∈ Q j)
  suffices hext : ∃ D : nerve J ⟶ E, ∀ j, R j (nerveSubsetInclusion (Set.Iic j) ≫ D) by
    obtain ⟨D, hD⟩ := hext
    refine ⟨D, ?_, fun j ↦ ⟨?_, fun hj ↦ ?_⟩⟩
    · have h := (hD ⊥).1
      rw [← Category.assoc] at h
      exact h
    · have h := (hD j).2.1
      rw [← Category.assoc] at h
      convert h using 2
      refine nerve_hom_ext_of_vertices fun x ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
      fin_cases i <;> rfl
    · have h := (hD j).2.2 hj
      rw [← Category.assoc] at h
      exact h
  refine exists_nerve_hom_of_forall_exists_extension R fun j D hD ↦ ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ j) with rfl | hj
  · refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ x₀, ?_, ?_, ?_, fun h ↦ (lt_irrefl _ h).elim⟩
    · apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      exact (not_lt_bot (x.obj 0).property).elim
    · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (nerveLEVertex _ ≫ _) (𝟙 _),
        Category.id_comp]
    · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (nerveLEEdge _ ≫ _)
        (stdSimplex.σ (0 : Fin 1))]
      exact hid
  have hbot : nerveLEVertex (⟨⊥, hj⟩ : Set.Iio j) ≫ D = x₀ := by
    have h := (hD ⊥ hj).1
    rw [← Category.assoc] at h
    exact h
  obtain ⟨D₁, hD₁, hP⟩ := hcone j hj D hbot fun i ↦ by
    have h := (hD i.val i.property).2.1
    rw [← Category.assoc] at h
    convert h using 2
    refine nerve_hom_ext_of_vertices fun x ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases i <;> rfl
  have hbot₁ : nerveLEVertex (⟨⊥, bot_le⟩ : Set.Iic j) ≫ D₁ = x₀ := by
    rw [← hbot, ← hD₁, ← Category.assoc]
    rfl
  obtain ⟨d, hd₁, hd₀, hσ⟩ := hstep j _ hP (by rw [← Category.assoc, δ_one_nerveLEEdge, hbot₁])
  rw [← Category.assoc, δ_zero_nerveLEEdge] at hd₁
  obtain ⟨D₂, h₂, h₂top, h₂σ⟩ := exists_nerve_hom_comp_edge D₁ d hd₁
  have hrestrict {X : SSet.{u}} (a : X ⟶ nerve (belowTop (Set.Iic j))) :
      (a ≫ nerveSubsetInclusion _) ≫ D₂ = (a ≫ nerveSubsetInclusion _) ≫ D₁ := by
    rw [Category.assoc, h₂, Category.assoc]
  have hne {i : J} (hi : i < j) : (⟨i, hi.le⟩ : Set.Iic j) ∈ belowTop (Set.Iic j) :=
    fun h ↦ hi.ne (congrArg Subtype.val h)
  refine ⟨D₂, ?_, ?_, ?_, fun _ ↦ h₂top ▸ hd₀⟩
  · let m : Set.Iio j →o belowTop (Set.Iic j) :=
      ⟨fun i ↦ ⟨⟨i.val, i.property.le⟩, hne i.property⟩, fun _ _ h ↦ h⟩
    have e : nerveSubsetMap Set.Iio_subset_Iic_self =
        nerveMap m.monotone.functor ≫ nerveSubsetInclusion (belowTop (Set.Iic j)) :=
      nerve_hom_ext_of_vertices fun _ ↦ rfl
    rw [e, hrestrict, ← e, hD₁]
  · have e : nerveLEVertex (⟨⊥, bot_le⟩ : Set.Iic j) =
        nerveLEVertex (⟨⟨⊥, bot_le⟩, hne hj⟩ : belowTop (Set.Iic j)) ≫ nerveSubsetInclusion _ :=
      nerve_hom_ext_of_vertices fun _ ↦ rfl
    rw [e, hrestrict, ← e, hbot₁]
  · obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := h₂σ ⟨⊥, bot_le⟩ (hne hj)
    rw [← hσ₁]
    exact hσ σ hσ₂ hσ₀

end

end HigherToposTheory
