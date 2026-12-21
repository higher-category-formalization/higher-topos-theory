module

public import HigherToposTheory.Chapter1.AccessibleSurjectivitySubcategories
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Limits.Types.Filtered

@[expose] public section

/-!
# Small generation by surjectivity tests at a regular cardinal

The proof adapts the Book's `AccessibleSurjectivitySubcategories` to a
common regular arity μ. The closure takes μ stages so that every μ-small
tuple of indices already occurs together at one stage.
-/

open CategoryTheory Limits ConcreteCategory
open Cardinal.SharplyLT
open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT

universe u v w

namespace HigherToposTheory.EnrichedModel

open HigherToposTheory

noncomputable section

variable {C : Type v} [Category.{w} C] {I : Type u}
  {μ : Cardinal.{u}} [Fact μ.IsRegular]
  (F G : I → C ⥤ Type u) (α : ∀ i, F i ⟶ G i)
  [hFμ : ∀ i, (F i).IsCardinalAccessible μ]
  [hGμ : ∀ i, (G i).IsCardinalAccessible μ]


private theorem exists_stage_surjectivity_witness {J : Type u} [PartialOrder J] [IsCardinalFiltered J μ]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ i, Function.Surjective ((α i).app c.pt))
    (j : J) (i : I) (y : (G i).obj (D.obj j)) :
    ∃ (k : J) (e : j ⟶ k) (x : (F i).obj (D.obj k)),
      (α i).app (D.obj k) x = (G i).map (D.map e) y := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  obtain ⟨x, hx⟩ := h i ((G i).map (c.ι.app j) y)
  let (i : I) := (F i).preservesColimitsOfShape_of_isCardinalAccessible μ J
  let (i : I) := (G i).preservesColimitsOfShape_of_isCardinalAccessible μ J
  obtain ⟨l, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (F i) hc) x
  have hz' : (F i).map (c.ι.app l) z = x := hz
  have heq : (G i).map (c.ι.app l) ((α i).app (D.obj l) z) =
      (G i).map (c.ι.app j) y :=
    (congr_hom ((α i).naturality (c.ι.app l)) z).symm.trans
      ((congrArg ((α i).app c.pt) hz').trans hx)
  obtain ⟨k, a, b, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff
    (D ⋙ G i) (isColimitOfPreserves (G i) hc)).1 heq
  exact ⟨k, b, (F i).map (D.map a) z,
    (congr_hom ((α i).naturality (D.map a)) z).trans hk⟩

private theorem small_stage_superset {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hκ : μ.SharplyLT κ) (hI : HasCardinalLT I κ)
    {J : Type u} [PartialOrder J] [IsCardinalFiltered J μ] {D : J ⥤ C} {c : Cocone D}
    (hc : IsColimit c) (h : ∀ i, Function.Surjective ((α i).app c.pt))
    (hG : ∀ j i, HasCardinalLT ((G i).obj (D.obj j)) κ)
    (A : Set J) (hA : HasCardinalLT A κ) :
    ∃ B : Set J, A ⊆ B ∧ IsCardinalFiltered B μ ∧ HasCardinalLT B κ ∧
      ∀ j : B, ∀ i : I, ∀ y : (G i).obj (D.obj j.val),
        ∃ (k : B) (e : j.val ⟶ k.val) (x : (F i).obj (D.obj k.val)),
          (α i).app (D.obj k.val) x = (G i).map (D.map e) y := by
  classical
  let liftAt (j : J) (i : I) (y : (G i).obj (D.obj j)) :=
    (exists_stage_surjectivity_witness (μ := μ) F G α hc h j i y).choose
  let witnesses (B : Set J) := Σ j : B, Σ i : I, (G i).obj (D.obj j.val)
  let requested (B : Set J) := B ∪ Set.range
    (fun t : witnesses B ↦ liftAt t.1.val t.2.1 t.2.2)
  have hrequested (B : Set J) (hB : HasCardinalLT B κ) :
      HasCardinalLT (requested B) κ := by
    refine hasCardinalLT_union ((Cardinal.IsRegular.aleph0_le (show μ.IsRegular from Fact.out)).trans hκ.le) hB (HasCardinalLT.of_surjective ?_ _
      Set.rangeFactorization_surjective)
    exact hasCardinalLT_sigma _ _ hB fun j ↦ hasCardinalLT_sigma _ _ hI (hG j.val)
  have chooseNext (B : Set J) (hB : HasCardinalLT B κ) :
      ∃ B' : Set J, requested B ⊆ B' ∧ IsCardinalFiltered B' μ ∧ HasCardinalLT B' κ :=
    hκ.exists_isCardinalFiltered_set (requested B) (hrequested B hB)
  let next (B : Set J) :=
    if hB : HasCardinalLT B κ then (chooseNext B hB).choose else B
  have next_spec (B : Set J) (hB : HasCardinalLT B κ) :
      requested B ⊆ next B ∧ IsCardinalFiltered (next B) μ ∧ HasCardinalLT (next B) κ := by
    have e : next B = (chooseNext B hB).choose := dite_eq_left hB
    rw [e]
    exact (chooseNext B hB).choose_spec
  have hnext (B : Set J) : B ≤ next B := by
    by_cases hB : HasCardinalLT B κ
    · exact Set.subset_union_left.trans (next_spec B hB).1
    · simp [next, hB]
  let stages (n : μ.ord.ToType) := supTransfiniteIterate next n A
  have hmono : Monotone stages := supTransfiniteIterate_monotone _ hnext
  have hsmall (n : μ.ord.ToType) : HasCardinalLT (stages n) κ := by
    induction n using SuccOrder.limitRecOn with
    | isMin n hn =>
      have := Cardinal.nonempty_ord_toType (c := μ) (Cardinal.IsRegular.ne_zero Fact.out)
      let := WellFoundedLT.toOrderBot μ.ord.ToType
      simpa [stages, hn.eq_bot] using hA
    | succ n hn ih =>
      dsimp only [stages]
      rw [supTransfiniteIterate_succ_of_not_isMax _ _ hn]
      exact (next_spec _ ih).2.2
    | isSuccLimit n hn ih =>
      dsimp only [stages]
      rw [supTransfiniteIterate_limit _ _ hn, Set.iSup_eq_iUnion]
      exact hasCardinalLT_iUnion _
        (HasCardinalLT.of_injective (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt)
          _ Subtype.val_injective) (fun j ↦ ih _ j.prop)
  have hμ : μ.IsRegular := Fact.out
  let : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ.aleph0_le
  let B := ⋃ n, stages n
  have hstep (n : μ.ord.ToType) : stages (Order.succ n) = next (stages n) :=
    supTransfiniteIterate_succ _ _ _
  have hle : A ⊆ B := by
    have := Cardinal.nonempty_ord_toType (c := μ) hμ.ne_zero
    let := WellFoundedLT.toOrderBot μ.ord.ToType
    exact (by simp [stages] : A ⊆ stages ⊥).trans (Set.subset_iUnion _ _)
  have hfiltered : IsCardinalFiltered B μ :=
    isCardinalFiltered_preorder _ _ (fun K f hK ↦ by
      have hK' := (hasCardinalLT_iff_cardinal_mk_lt _ _).2 hK
      have (k : K) : ∃ n, (f k).val ∈ stages n := Set.mem_iUnion.1 (f k).prop
      choose n hn using this
      let l := IsCardinalFiltered.max n hK'
      let : IsCardinalFiltered (stages (Order.succ l)) μ :=
        hstep l ▸ (next_spec _ (hsmall l)).2.1
      let v (k : K) : stages (Order.succ l) :=
        ⟨(f k).val, hmono ((leOfHom (IsCardinalFiltered.toMax n hK' k)).trans
          (Order.le_succ l)) (hn k)⟩
      let z := IsCardinalFiltered.max v hK'
      exact ⟨⟨z.val, Set.subset_iUnion _ _ z.prop⟩,
        fun k ↦ leOfHom (IsCardinalFiltered.toMax v hK' k)⟩)
  refine ⟨B, hle, hfiltered,
    hasCardinalLT_iUnion _ (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt) hsmall, ?_⟩
  intro j i y
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 j.prop
  have hmem : liftAt j.val i y ∈ stages (Order.succ n) := by
    rw [hstep]
    exact (next_spec _ (hsmall n)).1 (Or.inr ⟨⟨⟨j.val, hn⟩, i, y⟩, rfl⟩)
  obtain ⟨e, x, hx⟩ := (exists_stage_surjectivity_witness (μ := μ) F G α hc h j.val i y).choose_spec
  exact ⟨⟨liftAt j.val i y, Set.subset_iUnion _ _ hmem⟩, e, x, hx⟩

omit [∀ i, (F i).IsCardinalAccessible μ] in
private theorem surjective_of_isColimit_of_later_lifts {J : Type u} [SmallCategory J] [IsCardinalFiltered J μ]
    {D : J ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ (j : J) (i : I) (y : (G i).obj (D.obj j)),
      ∃ (k : J) (e : j ⟶ k) (x : (F i).obj (D.obj k)),
        (α i).app (D.obj k) x = (G i).map (D.map e) y) :
    ∀ i, Function.Surjective ((α i).app c.pt) := by
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  let (i : I) := (G i).preservesColimitsOfShape_of_isCardinalAccessible μ J
  intro i y
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (G i) hc) y
  obtain ⟨k, e, x, hx⟩ := h j i z
  refine ⟨(F i).map (c.ι.app k) x, ?_⟩
  calc
    _ = (G i).map (c.ι.app k) ((α i).app (D.obj k) x) :=
      congr_hom ((α i).naturality (c.ι.app k)) x
    _ = (G i).map (c.ι.app j) z := by
      rw [hx]
      exact congr_hom (((G i).map_comp (D.map e) (c.ι.app k)).symm.trans
        ((G i).congr_map (c.w e))) z
    _ = y := hz

private theorem exists_small_surjectivity_presentation
    [IsCardinalAccessibleCategory C μ]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] (hκ : μ.SharplyLT κ)
    (hI : HasCardinalLT I κ)
    (hG : ∀ {X : C}, IsCardinalPresentable X μ → ∀ i, HasCardinalLT ((G i).obj X) κ)
    {X : C} (hX : ∀ i, Function.Surjective ((α i).app X)) :
    ∃ (J : Type u) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ),
      ((isCardinalPresentable C κ) ⊓
        (fun Y : C ↦ ∀ i, Function.Surjective ((α i).app Y))).colimitsOfShape J X := by
  classical
  let P : ObjectProperty C := fun Y ↦ ∀ i, Function.Surjective ((α i).app Y)
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C μ).exists_colimitsOfShape X
  obtain ⟨J, _, hJ, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ μ
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  let p := p₀.reindex e
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT μ κ J)
  let L : K ⥤ C := functor μ κ p
  let good := {A : K // P (L.obj A)}
  have exists_good (A : Set J) (hA : HasCardinalLT A κ) :
      ∃ B : good, A ⊆ B.val.val := by
    obtain ⟨B, hAB, hBfilt, hBsmall, hB⟩ :=
      small_stage_superset F G α hκ hI p.isColimit hX
        (fun j ↦ hG (p.prop_diag_obj j)) A hA
    let B' : K := ⟨B, hBfilt, hBsmall⟩
    have hB' : P (L.obj B') := by
      let : IsCardinalFiltered B'.val μ := B'.prop.1
      let : HasColimitsOfShape B'.val C :=
        HasCardinalFilteredColimits.hasColimitsOfShape C μ B'.val
      apply surjective_of_isColimit_of_later_lifts (μ := μ) F G α
        (colimit.isColimit (B'.val.mono_coe.functor ⋙ p.diag))
      intro j i y
      obtain ⟨k, e', x, hx⟩ := hB j i y
      exact ⟨k, homOfLE (leOfHom e'), x, hx⟩
    exact ⟨⟨B', hB'⟩, hAB⟩
  let : IsCardinalFiltered good κ := isCardinalFiltered_preorder good κ
    (fun Z A hA ↦ by
      obtain ⟨B, hB⟩ := exists_good (⋃ z, (A z).val.val)
        (hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hA)
          (fun z ↦ (A z).val.prop.2))
      exact ⟨B, fun z ↦ (Set.subset_iUnion (fun z ↦ (A z).val.val) z).trans hB⟩)
  let : IsFiltered good := isFiltered_of_isCardinalFiltered good κ
  let : IsDirectedOrder good := IsFiltered.isDirectedOrder good
  let hmon : Monotone (Subtype.val : good → K) := fun _ _ h ↦ h
  let : hmon.functor.Final := (Monotone.final_functor_iff hmon).2 fun B ↦
    exists_good B.val B.prop.2
  let D : good ⥤ C := hmon.functor ⋙ L
  let c : Cocone D := (cocone μ κ p).whisker hmon.functor
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm
    (isColimit μ κ p)
  refine ⟨good, inferInstance, inferInstance, ⟨⟨D, c.ι, hc⟩, fun B ↦ ⟨?_, B.prop⟩⟩⟩
  let E := B.val.val.mono_coe.functor ⋙ p.diag
  let (b : B.val.val) : IsCardinalPresentable (E.obj b) κ := by
    let : IsCardinalPresentable (E.obj b) μ := p.prop_diag_obj b.val
    exact isCardinalPresentable_of_le _ hκ.le
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit E) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ _ ((Cardinal.IsRegular.aleph0_le (show μ.IsRegular from Fact.out)).trans hκ.le)).2 B.val.prop.2)

include hFμ hGμ in
/-- A full subcategory of a μ-accessible category defined by a small
family of μ-accessible set-valued surjectivity tests is
accessible. -/
theorem isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity
    [IsCardinalAccessibleCategory C μ] :
    IsAccessibleSubcategory.{u} (fun X : C ↦ ∀ i, Function.Surjective ((α i).app X)) := by
  let P : ObjectProperty C := fun X ↦ ∀ i, Function.Surjective ((α i).app X)
  let R := ⨆ i, (isCardinalPresentable C μ).map (G i)
  obtain ⟨κ₁, hκ₁, h₁⟩ := HasCardinalLT.exists_regular_cardinal.{u} I
  obtain ⟨κ₂, _, h₂⟩ := ObjectProperty.le_isCardinalPresentable.{u} R
  let : Fact κ₁.IsRegular := ⟨hκ₁⟩
  obtain ⟨κ, _, hκ, hκI, hκG⟩ := Cardinal.SharplyLT.exists_of_triple μ κ₁ κ₂
  let : IsCardinalAccessibleCategory C κ := hκ.isCardinalAccessibleCategory C
  let Q := isCardinalPresentable C κ ⊓ P
  let : ObjectProperty.EssentiallySmall.{u} Q := ObjectProperty.EssentiallySmall.of_le inf_le_left
  obtain ⟨Q₀, hQ₀, hQP, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le Q
  refine ⟨κ, inferInstance, ⟨?_, Q₀, hQ₀, hQP.trans inf_le_right, ?_⟩⟩
  · intro J _ _
    let : IsCardinalFiltered J μ := IsCardinalFiltered.of_le (J := J) hκ.le
    refine ⟨fun X ⟨p⟩ ↦ surjective_of_isColimit_of_later_lifts (μ := μ) F G α p.isColimit
      (fun j i y ↦ ?_)⟩
    obtain ⟨x, hx⟩ := p.prop_diag_obj j i y
    exact ⟨j, 𝟙 _, x, hx.trans (by simp)⟩
  · intro X hX
    have hsmall {Y : C} (hY : IsCardinalPresentable Y μ) (i : I) :
        HasCardinalLT ((G i).obj Y) κ := by
      let : IsCardinalPresentable ((G i).obj Y) κ₂ :=
        h₂ _ ((le_iSup (fun i ↦ (isCardinalPresentable C μ).map (G i)) i) _
          (ObjectProperty.prop_map_obj _ _ hY))
      exact (Types.isCardinalPresentable_iff κ).1 (isCardinalPresentable_of_le _ hκG.le)
    obtain ⟨J, hJ, hJκ, hp⟩ := exists_small_surjectivity_presentation F G α
      hκ (h₁.of_le hκI.le) @hsmall hX
    let : PartialOrder J := hJ
    refine ⟨J, inferInstance, hJκ, ?_⟩
    rw [← ObjectProperty.colimitsOfShape_isoClosure]
    exact (ObjectProperty.colimitsOfShape_monotone _ hQ) _ hp


end

end HigherToposTheory.EnrichedModel
