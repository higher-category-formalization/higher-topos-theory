module

import HigherToposTheory.Chapter6.SheafifiedChartExtensions

/-!
# Controls and witnesses for sheafified chart-label matching

These examples exercise the separating controls for `HigherToposTheory.HCFMatching`:

1. On the discrete two-point space `Bool` covered by its singleton charts `{false}` and `{true}`,
   the full open `Set.univ` carries a locally constant supported section in every simplicial degree
   while `raw` is empty there (no single chart contains both points). Conversely, on the empty open
   `∅`, two distinct constant raw labels map to the same unique locally constant section. Thus
   `includeRaw` is neither globally surjective nor globally injective.
2. For an arbitrary boundary map `a : ∂Δ[n] ⟶ labelSet D`, two possibly degenerate boundary
   presentations `f : ⦋m₁⦌ ⟶ ⦋n⦌` and `g : ⦋m₂⦌ ⟶ ⦋n⦌` of any dimensions whose chosen subfaces
   have the same image recover the exact same chart index, even if distinct chart names share the
   same open set.
3. Giving two differently named charts `false`, `true` the same full open `Set.univ` on discrete
   `Bool`, the categorical coproduct mediator for the swapped cofan in `Sh Bool` interchanges both
   sheets of any section (and in particular flips the nonconstant section `switching d`) rather
   than collapsing distinct generators with equal opens.
4. With an empty chart-label simplicial set, the degreewise sheaf still has a unique section over
   `∅`, yet admits a unique morphism to every cover-sheaf in `Sh X` and every bundled sheaf in
   `TopCat.Sheaf (Type 0) (TopCat.of X)`, exhibiting the empty coproduct as an initial object.
5. The singleton open basis on `Bool` supplies a concrete witness for
   `exists_local_extension_locOpens`.
-/

open CategoryTheory Limits Opposite SSet Set TopologicalSpace
open HigherToposTheory HigherToposTheory.HCFMatching
open scoped Simplicial

namespace HigherToposTheory.Examples.SheafifiedChartMatching

/-! ### 1. Disconnected two-point space with singleton charts -/

/-- Singleton open charts on the discrete two-point space `Bool`. -/
def singletonCharts : Charts two Bool where
  dom _ b := {b}
  open_dom _ _ := isOpen_discrete _
  map_dom _ _ := le_rfl

/-- The identity section on `Set.univ` over `singletonCharts` is locally constant and supported. -/
def singletonSwitch (d : SimplexCategoryᵒᵖ) : Sec singletonCharts Set.univ d where
  val x := x.val
  support _ := Set.mem_singleton _
  locally x := ⟨{x.val}, isOpen_discrete _, Set.mem_singleton _, fun _ hy => hy⟩

/-- Over `Set.univ`, `raw singletonCharts Set.univ` is empty in every degree while `loc` is
nonempty, so `includeRaw` is not surjective. -/
example (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((raw singletonCharts Set.univ : SSet).obj d) ∧
      Nonempty ((loc singletonCharts Set.univ).obj d) ∧
      ¬ Function.Surjective ((includeRaw singletonCharts Set.univ).app d) := by
  have hempty : IsEmpty ((raw singletonCharts Set.univ : SSet).obj d) := by
    refine ⟨fun a => ?_⟩
    have hf : false ∈ ({a.val} : Set Bool) := a.property (Set.mem_univ false)
    have ht : true ∈ ({a.val} : Set Bool) := a.property (Set.mem_univ true)
    exact Bool.false_ne_true (hf.trans ht.symm)
  refine ⟨hempty, ⟨singletonSwitch d⟩, fun hsurj => ?_⟩
  obtain ⟨a, _⟩ := hsurj (singletonSwitch d)
  exact hempty.false a

/-- Over `∅`, `false` and `true` are distinct raw sections whose images under `includeRaw` agree,
so `includeRaw` is not injective. -/
example (d : SimplexCategoryᵒᵖ) :
    ¬ Function.Injective ((includeRaw singletonCharts ∅).app d) := by
  intro hinj
  let a₀ : (raw singletonCharts ∅ : SSet).obj d := ⟨false, Set.empty_subset _⟩
  let a₁ : (raw singletonCharts ∅ : SSet).obj d := ⟨true, Set.empty_subset _⟩
  have heq : (includeRaw singletonCharts ∅).app d a₀ =
      (includeRaw singletonCharts ∅).app d a₁ :=
    (empty_sections singletonCharts d).uniq _ |>.trans
      ((empty_sections singletonCharts d).uniq _).symm
  exact Bool.false_ne_true (congrArg Subtype.val (hinj heq))

/-! ### 2. Degenerate boundary presentations preserve literal chart indices -/

/-- Whenever two boundary simplices of arbitrary dimensions have subfaces with the same image in
`⦋n⦌`, `readLabel` recovers the exact same chart index. -/
example {X I : Type} {D : I → Set X} {n m₁ m₂ : ℕ} (a : BLabels D n)
    (f : ⦋m₁⦌ ⟶ ⦋n⦌) (hf : ¬ Function.Surjective f.toOrderHom) (t₁ : Faces m₁)
    (g : ⦋m₂⦌ ⟶ ⦋n⦌) (hg : ¬ Function.Surjective g.toOrderHom) (t₂ : Faces m₂)
    (him : img f.op t₁ = img g.op t₂) :
    (readLabel a f hf).value t₁ = (readLabel a g hg).value t₂ := by
  rw [read_face, read_face]
  congr 1

/-! ### 3. Distinct generators sharing the same open are not collapsed by the coproduct -/

/-- The swapped cofan on `double` exchanges the `false` and `true` sheets. -/
def swappedCofan (d : SimplexCategoryᵒᵖ) :
    Cofan (fun j : two.obj d => reprOpen (domOpen double d j)) :=
  Cofan.mk (sheafLevel double d) (fun j => sheet double d (!j))

/-- The colimit mediator for `swappedCofan` flips the label at every point of every section,
and in particular flips the nonconstant section `switching d`. -/
example (d : SimplexCategoryᵒᵖ) (U : SiteOpen Bool) (s : Sec double U.val d) (x : U.val) :
    (((sheafIsColimit double d).desc (swappedCofan d)).hom.app (op U) s).val x = !(s.val x) := by
  let m : sheafLevel double d ⟶ sheafLevel double d :=
    (sheafIsColimit double d).desc (swappedCofan d)
  have hfac : ∀ j, sheet double d j ≫ m = sheet double d (!j) :=
    fun j => (sheafIsColimit double d).fac (swappedCofan d) ⟨j⟩
  have hgen (j : two.obj d) :
      atGenerators double d (level double d) m.hom j = generator double d (!j) := by
    have h1 := congrArg (fun f : reprOpen (domOpen double d j) ⟶ sheafLevel double d =>
      uliftYonedaEquiv.{0} f.hom) (hfac j)
    rw [detect] at h1
    exact h1.trans ((uliftYonedaEquiv.{0} (F := level double d)
      (X := domOpen double d (!j))).apply_symm_apply (generator double d (!j)))
  have hsheet := hom_on_sheets double d (level double d) m.hom s (s.val x)
  have hpt := congrArg
    (fun t : Sec double (fiberOpen double d s (s.val x)).val d => t.val ⟨x.val, x.property, rfl⟩)
    hsheet
  have hval : (m.hom.app (op U) s).val x =
      (atGenerators double d (level double d) m.hom (s.val x)).val
        ⟨x.val, s.support x⟩ := hpt
  exact hval.trans (by rw [hgen]; rfl)

/-! ### 4. Empty chart family yields an initial sheaf in both `Sh X` and `TopCat.Sheaf` -/

/-- The empty simplicial set of chart labels. -/
def emptySSet : SSet.{0} := (Functor.const _).obj PEmpty

/-- The vacuous chart structure on `emptySSet`. -/
def emptyCharts (X : Type) [TopologicalSpace X] : Charts emptySSet X where
  dom _ j := nomatch j
  open_dom _ j := nomatch j
  map_dom _ j := nomatch j

/-- With no chart labels, the sheaf still has a unique section over `∅`, yet admits a unique
morphism to every sheaf in `Sh X` and in `TopCat.Sheaf (Type 0) (TopCat.of X)`. -/
example (X : Type) [TopologicalSpace X] (d : SimplexCategoryᵒᵖ)
    (A : Sh X) (F : TopCat.Sheaf (Type 0) (TopCat.of X)) :
    Nonempty (Unique (Sec (emptyCharts X) ∅ d)) ∧
      Nonempty (Unique (sheafLevel (emptyCharts X) d ⟶ A)) ∧
      Nonempty (Unique (topCatSheafLevel (emptyCharts X) d ⟶ F)) := by
  refine ⟨⟨empty_sections (emptyCharts X) d⟩, ?_, ?_⟩
  · let t : Cofan (fun j : emptySSet.obj d => reprOpen (domOpen (emptyCharts X) d j)) :=
      Cofan.mk A (fun j => nomatch j)
    refine ⟨{
      default := (sheafIsColimit (emptyCharts X) d).desc t
      uniq := fun f => (sheafIsColimit (emptyCharts X) d).uniq t f (fun ⟨j⟩ => nomatch j) }⟩
  · let t : Cofan (fun j : emptySSet.obj d =>
        topCatReprOpen (siteOpenEquivOpens (domOpen (emptyCharts X) d j))) :=
      Cofan.mk F (fun j => nomatch j)
    refine ⟨{
      default := (topCatSheafIsColimit (emptyCharts X) d).desc t
      uniq := fun f => (topCatSheafIsColimit (emptyCharts X) d).uniq t f (fun ⟨j⟩ => nomatch j) }⟩

/-! ### 5. Concrete topological basis witness -/

theorem singletonBasisBool : IsTopologicalBasis (Set.range (fun b : Bool => ({b} : Set Bool))) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨b, rfl⟩
    exact isOpen_discrete _
  · intro x U hx _
    exact ⟨{x}, ⟨x, rfl⟩, Set.mem_singleton x, Set.singleton_subset_iff.mpr hx⟩

/-- Concrete witness of `hasLocalBoundaryFillers_locOpens` and `exists_local_extension_locOpens`
on the discrete two-point space with its singleton basis. -/
example (U : Opens Bool) {A B : SSet.{0}} [B.Finite] (i : A ⟶ B) [Mono i]
    (g : A ⟶ (locOpens (atlas (fun b : Bool => ({b} : Set Bool))
      (chart_open _ singletonBasisBool))).obj (op U))
    {x : Bool} (hx : x ∈ U) :
    ∃ (W : Opens Bool) (hWU : W ≤ U), x ∈ W ∧
      ∃ h : B ⟶ (locOpens (atlas (fun b : Bool => ({b} : Set Bool))
        (chart_open _ singletonBasisBool))).obj (op W),
        i ≫ h = g ≫ (locOpens (atlas (fun b : Bool => ({b} : Set Bool))
          (chart_open _ singletonBasisBool))).map (homOfLE hWU).op :=
  exists_local_extension_locOpens (fun b : Bool => ({b} : Set Bool)) singletonBasisBool i g hx

end HigherToposTheory.Examples.SheafifiedChartMatching
