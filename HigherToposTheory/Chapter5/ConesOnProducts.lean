module

public import HigherToposTheory.Chapter1.SimplicialCones
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import all HigherToposTheory.Chapter4.RelativeColimitOverCone
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SimplicialJoinRecognition
import all LeanFormalizations.Quasicategories.PosetNerveCones

/-!
# Right cone inclusions and products

A map `M ⟶ W` of simplicial sets is a *right cone inclusion* if it is isomorphic to the inclusion of
`M` into its right cone. We prove two closure properties.

* `IsRightConeInclusion.unionProd`: for right cone inclusions `M ⟶ W` and `M' ⟶ W'`, the inclusion
  of `W × M' ∪ M × W'` into `W × W'` is a right cone inclusion.
* `IsRightConeInclusion.nerveMap_of_orderTop`: adjoining a greatest element to a poset gives a right
  cone inclusion of nerves.

So a right cone is recognized by its cone point `w` and a map to the interval: every simplex extends
uniquely by copies of `w`, and `M` consists of the simplices which the interval coordinate sends to
the first vertex.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories AugmentedSimplexCategory
open scoped Simplicial CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace HigherToposTheory

noncomputable section

/-- The map `i : M ⟶ W` is isomorphic to the inclusion of `M` into its right cone. -/
@[expose] def IsRightConeInclusion {M W : SSet.{u}} (i : M ⟶ W) : Prop :=
  ∃ e : simplicialRightCone M ≅ W, simplicialRightConeDiagram.app M ≫ e.hom = i

namespace IsRightConeInclusion

local notation "pt" => (Δ[0] : SSet)
local notation "sJoin" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "sInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "sInr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "end₀" => SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
local notation "end₁" => SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))

/-- Every simplex of `W` has a unique extension by copies of the vertex `w` at its end. -/
private def IsConeVertex {W : SSet.{u}} (w : pt ⟶ W) : Prop := UniqueMixedSimplices (𝟙 W) w

/-- A vertex `w` and an interval coordinate `c` which exhibit `W` as a cone on `M`. -/
private structure ConeData {M W : SSet.{u}} (i : M ⟶ W) (w : pt ⟶ W) (c : W ⟶ Δ[1]) : Prop where
  mono : Mono i
  vertex : IsConeVertex w
  base : i ≫ c = end₀
  point : w ≫ c = end₁
  exists_base {n : ℕ} (t : Δ[n] ⟶ W) : t ≫ c = end₀ → ∃ x, t = x ≫ i
  exists_point {n : ℕ} (t : Δ[n] ⟶ W) : t ≫ c = end₁ → ∃ y, t = y ≫ w

private theorem ConeData.isRightConeInclusion {M W : SSet.{u}} {i : M ⟶ W} {w : pt ⟶ W}
    {c : W ⟶ Δ[1]} (h : ConeData i w c) : IsRightConeInclusion i := by
  have := h.mono
  have h' : UniqueMixedSimplices i w := fun p q x y ↦ by
    simpa only [Category.comp_id] using h.vertex (x ≫ i) y
  have : Mono w := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨f, ⟨hf, hg⟩, -⟩ := h'.existsUnique
  have := h'.isIso c h.base h.point (fun _ ↦ h.exists_base) (fun _ ↦ h.exists_point) f hf hg
  exact ⟨@asIso _ _ _ _ f this, hf⟩

private theorem hom_ext_blocks {p q : ℕ} {W : SSet.{u}} {s t : (Δ[p + q + 1] : SSet.{u}) ⟶ W}
    (hW : ∀ s t : sJoin (Δ[p] : SSet.{u}) Δ[q] ⟶ W, sInl _ _ ≫ s = sInl _ _ ≫ t →
      sInr _ _ ≫ s = sInr _ _ ≫ t → s = t)
    (hl : stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ s = stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ t)
    (hr : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ s = stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ t) : s = t := by
  let e : sJoin (Δ[p] : SSet.{u}) Δ[q] ⟶ Δ[p + q + 1] := (simplicialJoinStdIso p q).hom
  have : IsIso e := inferInstanceAs (IsIso (simplicialJoinStdIso p q).hom)
  have h₁ : sInl (Δ[p] : SSet.{u}) Δ[q] ≫ e = stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) :=
    simplicialJoinStdIso_inl p q
  have h₂ : sInr (Δ[p] : SSet.{u}) Δ[q] ≫ e = stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) :=
    simplicialJoinStdIso_inr p q
  refine (cancel_epi e).1 (hW _ _ ?_ ?_)
  · rw [← Category.assoc, ← Category.assoc, h₁, hl]
  · rw [← Category.assoc, ← Category.assoc, h₂, hr]

/-- A retraction of the cone on `W` extends every simplex by copies of its cone point. -/
private theorem exists_extension_of_retraction {W : SSet.{u}} {w : pt ⟶ W} (r : sJoin W pt ⟶ W)
    (hl : sInl W pt ≫ r = 𝟙 W) (hr : sInr W pt ≫ r = w) {p q : ℕ} (x : Δ[p] ⟶ W)
    (y : Δ[q] ⟶ pt) : ∃ t : Δ[p + q + 1] ⟶ W,
      stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ t = x ≫ 𝟙 W ∧ stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ t = y ≫ w :=
  ⟨splice x y ≫ r, by rw [← Category.assoc, splice_left, Category.assoc, hl],
    by rw [← Category.assoc, splice_right, Category.assoc, hr]⟩

/-- The cone point of a right cone. -/
private theorem isConeVertex_cone (K : SSet.{u}) : IsConeVertex (sInr K pt) := by
  intro p q x y
  refine existsUnique_of_exists_of_unique (exists_extension_of_retraction (foldCone K)
    (foldCone_inl K) (foldCone_apex K) x y) ?_
  rintro s t ⟨hs', hs⟩ ⟨ht', ht⟩
  have hl := hs'.trans ht'.symm
  have hc : s ≫ color K pt = t ≫ color K pt := by
    refine hom_ext_blocks (fun _ _ ↦ simplicialJoinStd_hom_ext) ?_ ?_
    · rw [← Category.assoc, ← Category.assoc, hl]
    · rw [← Category.assoc, ← Category.assoc, hs, ht]
  have hct : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ t ≫ color K pt = endpoint _ 1 := by
    rw [← Category.assoc, ht, Category.assoc, inr_color, pre_endpoint]
  refine color_ext s t hc fun k a i hi ↦ ?_
  fin_cases i
  · have hmono : StrictMono (inl' ⦋p⦌ ⦋q⦌).toOrderHom := by
      intro i j hij
      simpa only [Fin.lt_def, inl'_eval, Fin.val_cast, Fin.val_castAdd] using hij
    obtain ⟨b, rfl⟩ := through_block (n := p + q + 1) (p := p) (q := q)
      (inl' ⦋p⦌ ⦋q⦌) (inr' ⦋p⦌ ⦋q⦌) hmono (block_cases _ _) (t ≫ color K pt) a 0 1
      (endpoints_ne 0) hi hct
    rw [Category.assoc, Category.assoc, hl]
  · obtain ⟨z, hz⟩ := pure_right (a ≫ t) (by rw [Category.assoc]; exact hi)
    obtain ⟨z', hz'⟩ := pure_right (a ≫ s) (by rw [Category.assoc, hc]; exact hi)
    rw [hz, hz', stdSimplex.isTerminalObj₀.hom_ext z z']

private theorem coneData_cone (K : SSet.{u}) :
    ConeData (sInl K pt) (sInr K pt) (color K pt) where
  mono := mono_inl _ _
  vertex := isConeVertex_cone K
  base := inl_color _ _
  point := inr_color _ _
  exists_base t := pure_left t
  exists_point t := pure_right t

private theorem ConeData.of_iso {M W W' : SSet.{u}} {i : M ⟶ W} {w : pt ⟶ W} {c : W ⟶ Δ[1]}
    (h : ConeData i w c) (e : W ≅ W') : ConeData (i ≫ e.hom) (w ≫ e.hom) (e.inv ≫ c) where
  mono := have := h.mono; mono_comp _ _
  vertex p q x y := by
    obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := h.vertex (x ≫ e.inv) y
    refine ⟨t ≫ e.hom, ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, ht]
      simp
    · rw [← Category.assoc, ht', Category.assoc]
    · rintro s ⟨hs, hs'⟩
      rw [← hu (s ≫ e.inv) ⟨?_, ?_⟩]
      · simp
      · rw [← Category.assoc, hs]
        simp
      · rw [← Category.assoc, hs']
        simp
  base := by simpa using h.base
  point := by simpa using h.point
  exists_base t ht := by
    obtain ⟨x, hx⟩ := h.exists_base (t ≫ e.inv) (by simpa using ht)
    exact ⟨x, by rw [← Category.assoc, ← hx]; simp⟩
  exists_point t ht := by
    obtain ⟨x, hx⟩ := h.exists_point (t ≫ e.inv) (by simpa using ht)
    exact ⟨x, by rw [← Category.assoc, ← hx]; simp⟩

private theorem exists_coneData {M W : SSet.{u}} {i : M ⟶ W} (h : IsRightConeInclusion i) :
    ∃ w c, ConeData i w c := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨_, _, (coneData_cone M).of_iso e⟩

private theorem isConeVertex_prod {V W : SSet.{u}} {v : pt ⟶ V} {w : pt ⟶ W}
    (hv : IsConeVertex v) (hw : IsConeVertex w) : IsConeVertex (lift v w) := by
  intro p q x y
  obtain ⟨s, ⟨hs, hs'⟩, hsu⟩ := hv (x ≫ fst V W) y
  obtain ⟨t, ⟨ht, ht'⟩, htu⟩ := hw (x ≫ snd V W) y
  refine ⟨lift s t, ⟨?_, ?_⟩, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simpa
  · apply CartesianMonoidalCategory.hom_ext <;> simpa
  · rintro r ⟨hr, hr'⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      refine hsu _ ⟨?_, ?_⟩
      · rw [← Category.assoc, hr, Category.comp_id, Category.comp_id]
      · rw [← Category.assoc, hr', Category.assoc, lift_fst]
    · rw [lift_snd]
      refine htu _ ⟨?_, ?_⟩
      · rw [← Category.assoc, hr, Category.comp_id, Category.comp_id]
      · rw [← Category.assoc, hr', Category.assoc, lift_snd]

/-- The greatest element of a poset. -/
private abbrev topVertex (R : Type u) [PartialOrder R] [OrderTop R] : pt ⟶ nerve R :=
  SSet.const (ComposableArrows.mk₀ (⊤ : R))

private theorem inr_posetNerveConeRetraction (R : Type u) [PartialOrder R] [OrderTop R] :
    sInr (nerve R) pt ≫ posetNerveConeRetraction R = topVertex R := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let F := LeanFormalizations.Quasicategories.terminalAugmentation.obj (nerve R)
  have h := Functor.descOfIsLeftKanExtension_fac_app
    (LeanFormalizations.Quasicategories.augmentedOrdinalSum.lan.obj
      (F ⊠ LeanFormalizations.Quasicategories.terminalAugmentation.obj (Δ[0] : SSet.{u})))
    (LeanFormalizations.Quasicategories.augmentedOrdinalSum.lanUnit.app _) F
    (topConeUnit (P := R)) (op WithInitial.star, AugmentedSimplexCategory.inclusion.op.obj d)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (PUnit.unit, x)

/-- A simplex in the nerve of a poset is determined by its vertices. -/
private theorem nerve_hom_ext {R : Type u} [PartialOrder R] {n : ℕ} {s t : Δ[n] ⟶ nerve R}
    (h : ∀ i, (SSet.yonedaEquiv s).obj i = (SSet.yonedaEquiv t).obj i) : s = t :=
  SSet.yonedaEquiv.injective (ComposableArrows.ext h fun _ _ ↦ Subsingleton.elim _ _)

private theorem nerve_map_obj {R : Type u} [PartialOrder R] {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (s : Δ[n] ⟶ nerve R) (i : Fin (m + 1)) :
    (SSet.yonedaEquiv (stdSimplex.map f ≫ s)).obj i =
      (SSet.yonedaEquiv s).obj (f.toOrderHom i) := by
  rw [← SSet.yonedaEquiv_naturality]
  rfl

private theorem isConeVertex_top (R : Type u) [PartialOrder R] [OrderTop R] :
    IsConeVertex (topVertex R) := by
  intro p q x y
  refine existsUnique_of_exists_of_unique (exists_extension_of_retraction
    (posetNerveConeRetraction R) (simplicialJoinInl_posetNerveConeRetraction R)
    (inr_posetNerveConeRetraction R) x y) ?_
  rintro s t ⟨hs', hs⟩ ⟨ht', ht⟩
  have hl := hs'.trans ht'.symm
  have hr := hs.trans ht.symm
  refine nerve_hom_ext fun i ↦ ?_
  rcases block_cases ⦋p⦌ ⦋q⦌ i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact (nerve_map_obj _ s j).symm.trans
      ((congrArg (fun a : _ ⟶ nerve R ↦ (SSet.yonedaEquiv a).obj j)
      hl).trans (nerve_map_obj _ t j))
  · exact (nerve_map_obj _ s j).symm.trans
      ((congrArg (fun a : _ ⟶ nerve R ↦ (SSet.yonedaEquiv a).obj j)
      hr).trans (nerve_map_obj _ t j))

private theorem simplex_ext {T W : SSet.{u}} {f g : T ⟶ W}
    (h : ∀ n (s : Δ[n] ⟶ T), s ≫ f = s ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective z
  exact congrArg SSet.yonedaEquiv (h n s)

/-! ### Maps to the interval -/

/-- The value of a simplex of the interval at a vertex. -/
private def val {n : ℕ} (t : (Δ[n] : SSet.{u}) ⟶ Δ[1]) (i : Fin (n + 1)) : Fin 2 :=
  (stdSimplex.objEquiv (SSet.yonedaEquiv t)).toOrderHom i

private theorem val_mono {n : ℕ} (t : (Δ[n] : SSet.{u}) ⟶ Δ[1]) : Monotone (val t) :=
  (stdSimplex.objEquiv (SSet.yonedaEquiv t)).toOrderHom.monotone

private theorem val_ext {n : ℕ} {s t : (Δ[n] : SSet.{u}) ⟶ Δ[1]} (h : ∀ i, val s i = val t i) :
    s = t := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (h i)

private theorem val_const {n : ℕ} (k : Fin 2) (i : Fin (n + 1)) :
    val (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[n] : SSet.{u}) ⟶ Δ[1]) i = k := rfl

/-- The minimum of two interval coordinates. -/
private def intervalMin : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ((stdSimplex.objEquiv x.1).toOrderHom ⊓ (stdSimplex.objEquiv x.2).toOrderHom))
  naturality _ _ _ := rfl

private theorem val_intervalMin {n : ℕ} (s t : (Δ[n] : SSet.{u}) ⟶ Δ[1]) (i : Fin (n + 1)) :
    val (lift s t ≫ intervalMin) i = min (val s i) (val t i) := rfl

/-- The interval coordinate of the nerve of a poset which takes the value `1` at the greatest
element only. -/
private def topColor (R : Type u) [PartialOrder R] [OrderTop R] : nerve R ⟶ Δ[1] :=
  open Classical in
  { app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun i ↦ if x.obj i = ⊤ then 1 else 0, fun i j h ↦ by
        dsimp only
        split_ifs with h₁ h₂
        · exact le_rfl
        · exact (h₂ (top_le_iff.1 (h₁ ▸ leOfHom (x.map (homOfLE h))))).elim
        · exact Fin.zero_le _
        · exact le_rfl⟩)
    naturality _ _ _ := rfl }

private theorem val_topColor {R : Type u} [PartialOrder R] [OrderTop R] {n : ℕ}
    (s : Δ[n] ⟶ nerve R) (i : Fin (n + 1)) :
    val (s ≫ topColor R) i = 1 ↔ (SSet.yonedaEquiv s).obj i = ⊤ := by
  classical
  change (if (SSet.yonedaEquiv s).obj i = ⊤ then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs <;> simpa

private theorem eq_const_of_val {n : ℕ} {t : (Δ[n] : SSet.{u}) ⟶ Δ[1]} {k : Fin 2}
    (h : ∀ i, val t i = k) : t = SSet.const (stdSimplex.obj₀Equiv.symm k) :=
  val_ext fun i ↦ h i

private theorem range_const_of_mem {M W : SSet.{u}} {i : M ⟶ W} {w : pt ⟶ W} {c : W ⟶ Δ[1]}
    (h : ConeData i w c) {n : ℕ} {t : Δ[n] ⟶ W}
    (ht : SSet.yonedaEquiv t ∈ (Subcomplex.range i).obj _) : t ≫ c = end₀ := by
  obtain ⟨x, hx⟩ := ht
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.surjective x
  have : t = x ≫ i := SSet.yonedaEquiv.injective (hx.symm.trans (SSet.yonedaEquiv_comp _ _).symm)
  rw [this, Category.assoc, h.base, SSet.comp_const]

private theorem mem_range_of_factor {M W : SSet.{u}} {i : M ⟶ W} {n : ℕ} (x : Δ[n] ⟶ M) :
    SSet.yonedaEquiv (x ≫ i) ∈ (Subcomplex.range i).obj _ :=
  ⟨SSet.yonedaEquiv x, (SSet.yonedaEquiv_comp _ _).symm⟩

/-- The union product of two right cone inclusions is a right cone inclusion: the cone points of
both factors give the cone point of the product. -/
theorem unionProd {M W M' W' : SSet.{u}} {i : M ⟶ W} {i' : M' ⟶ W'} (h : IsRightConeInclusion i)
    (h' : IsRightConeInclusion i') :
    IsRightConeInclusion (Subcomplex.unionProd (Subcomplex.range i) (Subcomplex.range i')).ι := by
  obtain ⟨w, c, hc⟩ := exists_coneData h
  obtain ⟨w', c', hc'⟩ := exists_coneData h'
  have hv {n : ℕ} (t : Δ[n] ⟶ W ⊗ W') (k : Fin (n + 1)) :
      val (t ≫ (c ⊗ₘ c') ≫ intervalMin) k =
        min (val ((t ≫ fst _ _) ≫ c) k) (val ((t ≫ snd _ _) ≫ c') k) := rfl
  refine ConeData.isRightConeInclusion (w := lift w w') (c := (c ⊗ₘ c') ≫ intervalMin)
    ⟨inferInstance,
    isConeVertex_prod hc.vertex hc'.vertex, ?_, ?_, fun {n} t ht ↦ ?_, fun {n} t ht ↦ ?_⟩
  · refine simplex_ext fun n s ↦ ?_
    rw [← Category.assoc, SSet.comp_const]
    refine eq_const_of_val fun k ↦ (hv _ k).trans ?_
    have hs : SSet.yonedaEquiv (s ≫ (Subcomplex.unionProd (Subcomplex.range i)
        (Subcomplex.range i')).ι) ∈
          (Subcomplex.unionProd (Subcomplex.range i) (Subcomplex.range i')).obj _ :=
      (SSet.yonedaEquiv s).property
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hs with hs | hs
    · exact (congrArg (fun a ↦ min _ (val a k))
        (range_const_of_mem (t := (s ≫ _) ≫ snd _ _) hc' hs)).trans
        (min_eq_right (Fin.zero_le _))
    · exact (congrArg (fun a ↦ min (val a k) _)
        (range_const_of_mem (t := (s ≫ _) ≫ fst _ _) hc hs)).trans
        (min_eq_left (Fin.zero_le _))
  · refine (eq_const_of_val fun k ↦ (hv _ k).trans ?_)
    rw [lift_fst, lift_snd, hc.point, hc'.point]
    rfl
  · have hlast := (hv t (Fin.last n)).symm.trans (congrArg (val · (Fin.last n)) ht)
    have hz {s : (Δ[n] : SSet.{u}) ⟶ Δ[1]} (hs : val s (Fin.last n) = 0) : s = end₀ :=
      eq_const_of_val fun k ↦ Fin.le_zero_iff.1 ((val_mono s (Fin.le_last k)).trans hs.le)
    have hmem : SSet.yonedaEquiv t ∈
        (Subcomplex.unionProd (Subcomplex.range i) (Subcomplex.range i')).obj _ := by
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases min_choice (val ((t ≫ fst _ _) ≫ c) (Fin.last n))
        (val ((t ≫ snd _ _) ≫ c') (Fin.last n)) with hm | hm
      · obtain ⟨x, hx⟩ := hc.exists_base _ (hz (hm.symm.trans hlast))
        exact Or.inr (hx ▸ mem_range_of_factor x :
          SSet.yonedaEquiv (t ≫ fst _ _) ∈ (Subcomplex.range i).obj _)
      · obtain ⟨x, hx⟩ := hc'.exists_base _ (hz (hm.symm.trans hlast))
        exact Or.inl (hx ▸ mem_range_of_factor x :
          SSet.yonedaEquiv (t ≫ snd _ _) ∈ (Subcomplex.range i').obj _)
    exact ⟨SSet.yonedaEquiv.symm ⟨_, hmem⟩, SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl)⟩
  · have hk (k) := (hv t k).symm.trans (congrArg (val · k) ht)
    have h₁ : (t ≫ fst _ _) ≫ c = end₁ := eq_const_of_val fun k ↦
      top_le_iff.1 ((hk k).ge.trans (min_le_left _ _))
    have h₂ : (t ≫ snd _ _) ≫ c' = end₁ := eq_const_of_val fun k ↦
      top_le_iff.1 ((hk k).ge.trans (min_le_right _ _))
    obtain ⟨y, hy⟩ := hc.exists_point _ h₁
    obtain ⟨y', hy'⟩ := hc'.exists_point _ h₂
    refine ⟨y, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rw [hy, Category.assoc, lift_fst]
    · rw [hy', Category.assoc, lift_snd, stdSimplex.isTerminalObj₀.hom_ext y y']

/-- Adjoining a greatest element to a poset gives a right cone on its nerve. -/
theorem nerveMap_of_orderTop {L R : Type u} [PartialOrder L] [PartialOrder R] [OrderTop R]
    (f : L ↪o R) (hf : ∀ x, x ∈ Set.range f ↔ x ≠ ⊤) :
    IsRightConeInclusion (nerveMap f.monotone.functor) := by
  have hobj {n : ℕ} (s : Δ[n] ⟶ nerve L) (k : Fin (n + 1)) :
      (SSet.yonedaEquiv (s ≫ nerveMap f.monotone.functor)).obj k =
        f ((SSet.yonedaEquiv s).obj k) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  have hval {n : ℕ} {t : Δ[n] ⟶ nerve R} {k : Fin (n + 1)}
      (h : val (t ≫ topColor R) k = 0) : (SSet.yonedaEquiv t).obj k ≠ ⊤ := fun h' ↦ by
    rw [(val_topColor t k).2 h'] at h
    exact absurd h (by decide)
  refine ConeData.isRightConeInclusion (w := topVertex R) (c := topColor R) ⟨⟨fun a b h ↦ ?_⟩,
    isConeVertex_top R, ?_, ?_, fun {n} t ht ↦ ?_, fun {n} t ht ↦ ?_⟩
  · refine simplex_ext fun n s ↦ nerve_hom_ext fun k ↦ f.injective ?_
    rw [← hobj, ← hobj, Category.assoc, Category.assoc, h]
  · refine simplex_ext fun n s ↦ ?_
    rw [← Category.assoc, SSet.comp_const]
    refine eq_const_of_val fun k ↦ ?_
    by_contra h
    have h₁ := (val_topColor (s ≫ nerveMap f.monotone.functor) k).1
      ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left h)
    rw [hobj] at h₁
    exact (hf _).1 ⟨_, rfl⟩ h₁
  · refine eq_const_of_val fun k ↦ (val_topColor _ k).2 ?_
    rfl
  · have h (k) : ∃ x, f x = (SSet.yonedaEquiv t).obj k :=
      (hf _).2 (hval (congrArg (val · k) ht))
    choose g hg using h
    have hm : Monotone g := fun k l hkl ↦ f.le_iff_le.1 (by
      rw [hg, hg]
      exact leOfHom ((SSet.yonedaEquiv t).map (homOfLE hkl)))
    refine ⟨(SSet.yonedaEquiv (X := nerve L) (n := ⦋n⦌)).symm hm.functor, nerve_hom_ext fun k ↦ ?_⟩
    refine (hg k).symm.trans (Eq.trans ?_ (hobj _ k).symm)
    rfl
  · refine ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), nerve_hom_ext fun k ↦ ?_⟩
    refine ((val_topColor t k).1 (congrArg (val · k) ht)).trans ?_
    rfl

/-- A right cone inclusion is a monomorphism. -/
theorem mono {M W : SSet.{u}} {i : M ⟶ W} (h : IsRightConeInclusion i) : Mono i :=
  let ⟨_, _, h'⟩ := exists_coneData h
  h'.mono

/-- The cone point of a right cone is not a vertex of its base. -/
theorem comp_diagram_ne_point (K : SSet.{u}) (y : (Δ[0] : SSet) ⟶ K) :
    y ≫ simplicialRightConeDiagram.app K ≠ simplicialRightConePoint.app K := fun h ↦ by
  have h₀ : (y ≫ sInl K pt) ≫ color K pt = end₀ := by
    rw [Category.assoc, inl_color, SSet.comp_const]
  have h₁ : (y ≫ sInl K pt) ≫ color K pt = end₁ :=
    (congrArg (· ≫ color K pt) h).trans (inr_color K pt)
  exact absurd (congrArg (val · 0) (h₀.symm.trans h₁)) (by decide)

end IsRightConeInclusion

end

end HigherToposTheory
