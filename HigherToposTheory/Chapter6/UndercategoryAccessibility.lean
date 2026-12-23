module

public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.CompactFatUndercategoryObjects
import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.FilteredCategoricalEquivalences
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.KappaCofinalImpliesCofinal
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
import all HigherToposTheory.Chapter6.SlicePresentability
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Undercategories of accessible quasicategories

HTT Proposition 5.4.5.15 and Corollary 5.4.5.16
([printed pp. 442–443](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=460), April 9, 2017),
for the join undercategory `C_{p/}`. The statements for the fat undercategory `C^{p/}` follow along
the categorical equivalence `C_{p/} ⟶ C^{p/}`.

* `isKappaCompactObject_simplicialUndercategory` (HTT Lemma 5.4.5.13): an object of `C_{p/}` with
  `κ`-compact image in `C` is `κ`-compact.
* `IsKappaAccessibleQuasicategory.simplicialUndercategory` (HTT Proposition 5.4.5.15): if `C` is
  `τ`-accessible, `K` is `τ`-small and `p : K ⟶ C` has `τ`-compact values, then `C_{p/}` is
  `τ`-accessible, and an object of `C_{p/}` is `τ`-compact if and only if its image in `C` is.
* `IsAccessibleQuasicategory.simplicialUndercategory` (HTT Corollary 5.4.5.16): undercategories of
  small diagrams in accessible quasicategories are accessible.

The printed proposition assumes that `K` is `κ`-small for some `κ ≪ τ`. Only the `τ`-smallness of
`K` is used here. The printed form is
`IsKappaAccessibleQuasicategory.simplicialUndercategory_of_hasSharpCardinalBound`.

## Proof

The book shows that the full subcategory of `C_{p/}` on the objects with `τ`-compact image in `C`
generates `C_{p/}` under `τ`-filtered colimits, and concludes with 5.3.5.11. Here a colimit
presentation in `C` is lifted to `C_{p/}`. Let `x` be an object of `C_{p/}`, and write its image in
`C` as the colimit of a small `τ`-filtered cone `c` on compact generators, of shape `L`. Since `K`
is `τ`-small and `p` has `τ`-compact values, `x` receives an arrow in `C_{p/}` from an object `a`
over a leg `c(l) ⟶ colim c`. The restriction of `c` to `L_{l/}` is still a `τ`-filtered colimit
cone, because `L_{l/} ⟶ L` is cofinal (HTT Lemma 5.4.5.12, which uses the corrected form of
5.4.5.11(1)). The initial object of `L_{l/}` lies over `l`, so the restricted cone lifts to a
colimit cone of `C_{p/}` starting from `a`, and the lifted apex is equivalent to `x`. The diagram of
this cone takes values in the full subcategory of `C_{p/}` on the objects over the generators of `C`
and the values of `p`, which has a small model because `C` is locally small.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Comparing arrows in a left fibration -/

private theorem homMk_eq_of_edge_eq {X : SSet.{v}} {x y x' y' : X _⦋0⦌} (e : X.Edge x y)
    (e' : X.Edge x' y') (h : e.edge = e'.edge) (hx : x = x') (hy : y = y') :
    HomotopyCategory.homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫
      HomotopyCategory.homMk e' ≫ eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst hx hy
  obtain rfl : e = e' := Edge.ext h
  simp

private theorem mapHomotopyCategory_map_comp {X Y Z : SSet.{v}} [X.Quasicategory]
    (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X _⦋0⦌}
    (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory (f ≫ g)).map m =
      (mapHomotopyCategory g).map ((mapHomotopyCategory f).map m) := by
  obtain ⟨e, rfl⟩ := homMk_surjective m
  rfl

private theorem map_homMk_eq_of_edge_eq {E C : SSet.{v}} [E.Quasicategory] [C.Quasicategory]
    {π : E ⟶ C} {a a' z : E _⦋0⦌} {y w : C _⦋0⦌} (e : E.Edge a' z) (g : C.Edge y w) (h : a' = a)
    (he : (e.map π).edge = g.edge) (ha : π.app (op ⦋0⦌) a = y) (hz : π.app (op ⦋0⦌) z = w) :
    (mapHomotopyCategory π).map
        (eqToHom (congrArg HomotopyCategory.mk h.symm) ≫ HomotopyCategory.homMk e) ≫
      eqToHom (congrArg HomotopyCategory.mk hz) =
    eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk g := by
  subst h ha hz
  obtain rfl : e.map π = g := Edge.ext he
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- Two arrows of a left fibration with the same source are equivalent when their images differ
by an equivalence of the targets. -/
private theorem nonempty_iso_of_isLeftFibration {E C : SSet.{v}} [E.Quasicategory]
    [C.Quasicategory] {π : E ⟶ C} (hπ : IsLeftFibration π) {a x y : E _⦋0⦌}
    (α : HomotopyCategory.mk a ⟶ HomotopyCategory.mk x)
    (β : HomotopyCategory.mk a ⟶ HomotopyCategory.mk y)
    (j : HomotopyCategory.mk (π.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (π.app (op ⦋0⦌) y))
    (h : (mapHomotopyCategory π).map α ≫ j.hom = (mapHomotopyCategory π).map β) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨e, rfl⟩ := homMk_surjective α
  obtain ⟨f, rfl⟩ := homMk_surjective β
  obtain ⟨k, hk⟩ := homMk_surjective j.hom
  rw [← hk] at h
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := e.map π) (f := k) (g := f.map π) h
  obtain ⟨g, hg, -⟩ := exists_edge_lift_of_leftTwoHorn π (hπ 1 0 (by decide)) e f k t
  have : IsIso (HomotopyCategory.homMk g) :=
    isIso_homMk_of_isLeftFibration π hπ g (by rw [hg, hk]; infer_instance)
  exact ⟨asIso (HomotopyCategory.homMk g)⟩

/-- An arrow of `E'` into the image of `x` lifts to an arrow of `E` into `x` with the same image
in `C`, for an equivalence `F : E ⟶ E'` over `C` and a left fibration `E ⟶ C`. -/
private theorem exists_lift_of_equivalence_over {E E' C : SSet.{v}} [E.Quasicategory]
    [E'.Quasicategory] [C.Quasicategory] {F : E ⟶ E'} (hF : SSet.categoricalEquivalences F)
    {π : E ⟶ C} (hπ : IsLeftFibration π) (π' : E' ⟶ C) (hFπ : F ≫ π' = π)
    {a' : E' _⦋0⦌} {x : E _⦋0⦌} {y : C _⦋0⦌} (e' : E'.Edge a' (F.app (op ⦋0⦌) x))
    (g : C.Edge y (π.app (op ⦋0⦌) x)) (ha : π'.app (op ⦋0⦌) a' = y)
    (he : π'.app (op ⦋1⦌) e'.edge = g.edge) :
    ∃ (a : E _⦋0⦌) (ha : π.app (op ⦋0⦌) a = y)
      (α : HomotopyCategory.mk a ⟶ HomotopyCategory.mk x),
      (mapHomotopyCategory π).map α =
        eqToHom (congrArg HomotopyCategory.mk ha) ≫ HomotopyCategory.homMk g := by
  subst ha hFπ
  obtain rfl : e'.map π' = g := Edge.ext he
  obtain ⟨ff⟩ := ((SimplicialMap.isGeometricEquivalence_iff F).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hF)).1.ordinary
  have := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse F).1 hF).1
  let b := (mapHomotopyCategory F).objPreimage (HomotopyCategory.mk a')
  let ι : (mapHomotopyCategory F).obj b ≅ HomotopyCategory.mk a' :=
    (mapHomotopyCategory F).objObjPreimageIso _
  obtain ⟨b, hb⟩ : ∃ b₀ : E _⦋0⦌, HomotopyCategory.mk b₀ = b :=
    ⟨HomotopyCategory.objEquiv b, HomotopyCategory.objEquiv.symm_apply_apply b⟩
  let ι' : HomotopyCategory.mk (F.app (op ⦋0⦌) b) ≅ HomotopyCategory.mk a' :=
    eqToIso (congrArg (mapHomotopyCategory F).obj hb) ≪≫ ι
  let j : HomotopyCategory.mk (π'.app (op ⦋0⦌) a') ≅
      HomotopyCategory.mk ((F ≫ π').app (op ⦋0⦌) b) := ((mapHomotopyCategory π').mapIso ι').symm
  obtain ⟨k, hk⟩ := homMk_surjective j.hom
  obtain ⟨a, g₀, hd, hg₀, -⟩ := exists_equivalence_lift_at_target_of_isLeftFibration (F ≫ π') hπ k
    (by rw [hk]; infer_instance)
  let α₀ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk x :=
    ff.preimage (ι'.hom ≫ HomotopyCategory.homMk e')
  have hα₀ : (mapHomotopyCategory F).map α₀ = ι'.hom ≫ HomotopyCategory.homMk e' :=
    ff.map_preimage _
  refine ⟨a, hd, HomotopyCategory.homMk g₀ ≫ α₀, ?_⟩
  have h₁ : (mapHomotopyCategory (F ≫ π')).map (HomotopyCategory.homMk g₀) =
      eqToHom (congrArg HomotopyCategory.mk hd) ≫ j.hom := by
    have h := homMk_eq_of_edge_eq (g₀.map (F ≫ π')) k (congrArg Edge.edge hg₀) hd rfl
    rw [hk, eqToHom_refl, Category.comp_id] at h
    exact h
  have h₂ : (mapHomotopyCategory (F ≫ π')).map α₀ =
      (mapHomotopyCategory π').map ι'.hom ≫
        (mapHomotopyCategory π').map (HomotopyCategory.homMk e') :=
    (mapHomotopyCategory_map_comp F π' α₀).trans
      ((congrArg (mapHomotopyCategory π').map hα₀).trans
        ((mapHomotopyCategory π').map_comp ι'.hom (HomotopyCategory.homMk e')))
  exact ((mapHomotopyCategory (F ≫ π')).map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) h₁ h₂).trans ((Category.assoc _ _ _).trans
      (congrArg (eqToHom _ ≫ ·) (Iso.inv_hom_id_assoc ((mapHomotopyCategory π').mapIso ι') _))))

/-! ### Small models of full subcategories of undercategories -/

private theorem isFullyFaithful_of_categoricalEquivalences {X Y : SSet.{v}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} (hf : SSet.categoricalEquivalences f) :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf)).1

private theorem small_of_hasCardinalLT_nondegenerate {X : SSet.{v}} {κ : Cardinal.{u}}
    (hX : HasCardinalLT X.N κ) :
    FunctorToTypes.Small.{u} X := by
  have hN : Small.{u} X.N := hX.small
  intro d
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let _ : Small.{u} (Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌)) := small_sigma _
    apply small_of_surjective
      (f := fun pair : Σ s : X.N, (⦋n⦌ ⟶ ⦋s.dim⦌) ↦ X.map pair.2.op pair.1.simplex)
    intro x
    obtain ⟨m, f, _, ⟨a, ha⟩, hfx⟩ := X.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk a ha, f⟩, hfx.symm⟩

/-- Undercategories of diagrams of bounded size in a degreewise small simplicial set are degreewise
small. -/
private theorem small_simplicialUndercategory {K C : SSet.{v}} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hK : HasCardinalLT K.N κ) [FunctorToTypes.Small.{u} C]
    (p : K ⟶ C) : FunctorToTypes.Small.{u} (simplicialUndercategory p) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    have hJ : FunctorToTypes.Small.{u} (HigherToposTheory.simplicialJoin K (Δ[n] : SSet.{v})) :=
      small_of_hasCardinalLT_nondegenerate
        (IsKappaSmall.join hκ hK (hasCardinalLT_of_finite _ κ hκ))
    let : ∀ m : ℕ, Small.{u} ((HigherToposTheory.simplicialJoin K (Δ[n] : SSet.{v})) _⦋m⦌ →
        C _⦋m⦌) := fun m ↦
      let _ : Small.{u} ((HigherToposTheory.simplicialJoin K (Δ[n] : SSet.{v})) _⦋m⦌) :=
        hJ (op ⦋m⦌)
      let _ : Small.{u} (C _⦋m⦌) := inferInstance
      inferInstance
    apply small_of_injective (f := fun (s : (simplicialUndercategory p) _⦋n⦌) (m : ℕ)
      (z : (HigherToposTheory.simplicialJoin K (Δ[n] : SSet.{v})) _⦋m⦌) ↦
        (simplicialUndercategoryHomEquiv p Δ[n] (SSet.yonedaEquiv.symm s)).val.app (op ⦋m⦌) z)
    intro s t h
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialUndercategoryHomEquiv p Δ[n]).injective
    apply Subtype.ext
    apply SSet.hom_ext
    rintro ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ m => exact ConcreteCategory.hom_ext _ _ fun z ↦ congrFun (congrFun h m) z

/-- For a small set `S` of objects of a locally small `C` containing the values of `p`, the full
subcategory of `C_{p/}` on the objects over `S` is essentially small. -/
private theorem exists_essentiallySmall_undercategory {K C : SSet.{v}} [C.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u, v} C) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (S : Set (C _⦋0⦌)) (hS : Small.{u} S) (hp : ∀ k : K _⦋0⦌, p.app (op ⦋0⦌) k ∈ S) :
    ∃ (X : SSet.{v}) (_ : X.Quasicategory) (_ : IsEssentiallySmallQuasicategory.{u, v} X)
      (j : X ⟶ simplicialUndercategory p), SimplicialMap.IsFullyFaithful j ∧
      (∀ b : X _⦋0⦌, (simplicialUndercategoryProjection p).app (op ⦋0⦌) (j.app (op ⦋0⦌) b) ∈ S) ∧
      ∀ {M : SSet.{v}} (m : M ⟶ simplicialUndercategory p),
        (∀ t : M _⦋0⦌,
          (simplicialUndercategoryProjection p).app (op ⦋0⦌) (m.app (op ⦋0⦌) t) ∈ S) →
        ∃ m' : M ⟶ X, m' ≫ j = m := by
  let R : ObjectProperty C.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ S
  let E := fullSubcategory C R
  obtain ⟨p₀, rfl⟩ : ∃ p₀ : K ⟶ E.toSSet, p₀ ≫ E.ι = p :=
    ⟨Subcomplex.lift p (range_le_fullSubcategory_of_vertices R p hp), Subcomplex.lift_ι _ _⟩
  obtain ⟨D, hDs, hDq, e, he⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hLoc S hS
  let : D.Quasicategory := hDq
  let : FunctorToTypes.Small.{u} D := hDs
  let : InnerFibration E.ι := innerFibration_fullSubcategory_ι R
  let : E.toSSet.Quasicategory := quasicategory_of_innerFibration E.ι
  obtain ⟨q, hq₁, hq₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have hq : SSet.categoricalEquivalences q :=
    (SSet.categoricalEquivalences_iff_exists_inverse q).2 ⟨e, hq₂, hq₁⟩
  let π := simplicialUndercategoryProjection (p₀ ≫ E.ι)
  let : (simplicialUndercategory p₀).Quasicategory := quasicategory_simplicialUndercategory p₀
  let : (simplicialUndercategory (p₀ ≫ E.ι)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let B := simplicialUndercategory (p₀ ≫ q)
  let : B.Quasicategory := quasicategory_simplicialUndercategory _
  let P : simplicialUndercategory p₀ ⟶ B := simplicialUndercategoryPostcomp p₀ q
  have hP : SSet.categoricalEquivalences P :=
    ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q
      hq).simplicialUndercategoryPostcomp p₀).categoricalEquivalences
  obtain ⟨g, hg₁, hg₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse P).1 hP
  have hg : SSet.categoricalEquivalences g :=
    (SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨P, hg₂, hg₁⟩
  let j : simplicialUndercategory p₀ ⟶ simplicialUndercategory (p₀ ≫ E.ι) :=
    simplicialUndercategoryPostcomp p₀ E.ι
  have sq : IsPullback j (simplicialUndercategoryProjection p₀) π E.ι :=
    isPullback_simplicialUndercategory_fullSubcategory R p₀
  have hπ : IsLeftFibration π := isLeftFibration_simplicialUndercategoryProjection _
  let : InnerFibration π := ⟨fun _ _ _ ⟨i, _, hi⟩ ↦ hπ _ i hi⟩
  let : (pullback π E.ι).Quasicategory := quasicategory_of_iso sq.isoPullback.symm
  have hE : SimplicialMap.IsFullyFaithful E.ι := isFullyFaithful_fullSubcategory_ι R
  have hj : SimplicialMap.IsFullyFaithful j := by
    rw [← sq.isoPullback_hom_fst]
    exact isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso _))
      (isFullyFaithful_pullback_fst_of_innerFibration π E.ι hE)
  refine ⟨simplicialUndercategory p₀, inferInstance,
    ⟨B, small_simplicialUndercategory hκ hK _, inferInstance, g, hg⟩, j, hj, fun b ↦ ?_,
    fun {M} m hm ↦ ⟨sq.lift m
      (Subcomplex.lift (m ≫ π) (range_le_fullSubcategory_of_vertices R _ hm))
      (Subcomplex.lift_ι _ _).symm, sq.lift_fst _ _ _⟩⟩
  have h := congrArg (fun f : simplicialUndercategory p₀ ⟶ C ↦ f.app (op ⦋0⦌) b) sq.w
  exact (show _ = _ from h) ▸ (mem_fullSubcategory_obj_zero R _).1
    ((simplicialUndercategoryProjection p₀).app (op ⦋0⦌) b).property

/-- A small model of the full subcategory of `C_{p/}` on the objects over `S`. -/
private theorem exists_small_model_undercategory {K C : SSet.{v}} [C.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u, v} C) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (S : Set (C _⦋0⦌)) (hS : Small.{u} S) (hp : ∀ k : K _⦋0⦌, p.app (op ⦋0⦌) k ∈ S) :
    ∃ (B : SSet.{v}) (_ : B.Quasicategory) (_ : FunctorToTypes.Small.{u} B)
      (f : B ⟶ simplicialUndercategory p), SimplicialMap.IsFullyFaithful f ∧
      (∀ b : B _⦋0⦌, (simplicialUndercategoryProjection p).app (op ⦋0⦌) (f.app (op ⦋0⦌) b) ∈ S) ∧
      ∀ {M : SSet.{v}} (m : M ⟶ simplicialUndercategory p),
        (∀ t : M _⦋0⦌,
          (simplicialUndercategoryProjection p).app (op ⦋0⦌) (m.app (op ⦋0⦌) t) ∈ S) →
        ∃ m' : M ⟶ B, AreHomotopic (m' ≫ f) m := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  obtain ⟨X, hX, ⟨B, hBs, hBq, g, hg⟩, j, hj, hjS, hlift⟩ :=
    exists_essentiallySmall_undercategory hLoc hκ hK p S hS hp
  obtain ⟨P, -, hg₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse g).1 hg
  refine ⟨B, hBq, hBs, g ≫ j,
    isFullyFaithful_comp (isFullyFaithful_of_categoricalEquivalences hg) hj,
    fun b ↦ hjS (g.app (op ⦋0⦌) b), fun {M} m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hlift m hm
  have h := (((areHomotopic_iff_functionSpaceIsoClass_eq (P ≫ g) (𝟙 _)).2 hg₂).comp_right
    j).comp_left n
  rw [Category.id_comp] at h
  exact ⟨n ≫ P, by simpa only [Category.assoc] using h⟩

/-! ### Objects of an undercategory as filtered colimits -/

section Generation

variable {K C : SSet.{v}} {κ : Cardinal.{w}}

/-- Each vertex `l` of a small `κ`-filtered `L` is the image of an initial object under a cofinal
map from a small `κ`-filtered quasicategory, namely `L_{l/} ⟶ L`. -/
private theorem exists_cofinal_initialVertex {L : SSet.{v}} (hκ : κ.IsRegular)
    (hLs : FunctorToTypes.Small.{u} L) (hL : IsKappaFiltered L κ) (l : L _⦋0⦌) :
    ∃ (M : SSet.{v}) (_ : FunctorToTypes.Small.{u} M) (_ : IsKappaFiltered M κ) (ρ : M ⟶ L)
      (_ : IsCofinal ρ) (m : M _⦋0⦌), ρ.app (op ⦋0⦌) m = l ∧
        leftAnodyneExtensions (SSet.const m : (Δ[0] : SSet.{v}) ⟶ M) := by
  let : L.Quasicategory := hL.1
  obtain ⟨hM, hρ⟩ := hL.undercategoryProjection_kappaCofinal
    (hasCardinalLT_of_finite (Δ[0] : SSet.{v}).N κ hκ.aleph0_le) (SSet.const l)
  exact ⟨_, small_simplicialUndercategory (κ := Cardinal.aleph0.{u}) le_rfl
      (hasCardinalLT_of_finite _ _ le_rfl) _, hM, _,
    hρ.isCofinal hκ hM.isFiltered hL.isFiltered, simplicialUndercategoryIdVertex l,
    simplicialUndercategoryProjection_app_idVertex l,
    (isInitial_simplicialUndercategoryIdVertex l).leftAnodyneExtensions_point⟩

/-- Suppose `K` is `κ`-small and `p : K ⟶ C` has `κ`-compact values. If the image of `x` in `C` is
the apex of a small `κ`-filtered colimit cone `c`, then `x` is the apex of a small `κ`-filtered
colimit cone of `C_{p/}` whose diagram lies over objects of the diagram of `c`. -/
private theorem exists_colimitDiagram_undercategory
    (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (p.app (op ⦋0⦌) k))
    (x : (simplicialUndercategory p) _⦋0⦌) {L : SSet.{v}} (hLs : FunctorToTypes.Small.{u} L)
    (hL : IsKappaFiltered L κ) (c : simplicialRightCone L ⟶ C) (hc : IsColimitDiagram c)
    (i : HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex L)) ≅
      HomotopyCategory.mk ((simplicialUndercategoryProjection p).app (op ⦋0⦌) x)) :
    ∃ (M : SSet.{v}) (_ : FunctorToTypes.Small.{u} M) (_ : IsKappaFiltered M κ)
      (r : simplicialRightCone M ⟶ simplicialUndercategory p), IsColimitDiagram r ∧
      (∀ t : M _⦋0⦌, ∃ l : L _⦋0⦌, (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app M ≫ r).app (op ⦋0⦌) t) =
          (simplicialRightConeDiagram.app L ≫ c).app (op ⦋0⦌) l) ∧
      Nonempty (HomotopyCategory.mk (r.app (op ⦋0⦌) (simplicialRightConeVertex M)) ≅
        HomotopyCategory.mk x) := by
  let : C.Quasicategory := hC.quasicategory
  let π := simplicialUndercategoryProjection p
  let π' := fatUndercategoryProjection p
  let F := fatUndercategoryComparison p
  have hπ : IsLeftFibration π := isLeftFibration_simplicialUndercategoryProjection p
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  -- Move `x` along the equivalence to an object over the apex of `c`.
  obtain ⟨f, hf⟩ := homMk_surjective i.hom
  obtain ⟨y, g, hy, -, hg⟩ := exists_equivalence_lift_at_target_of_isLeftFibration π hπ f
    (by rw [hf]; infer_instance)
  have hcy : simplicialRightConePoint.app L ≫ c = SSet.const (π.app (op ⦋0⦌) y) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, hy, SSet.yonedaEquiv_comp]
    rfl
  -- Compactness of the diagram `p` provides an arrow into `y` over a leg of `c`.
  obtain ⟨l, e, he₀, he₁⟩ := exists_edge_from_stage_fatUndercategory hC hK p hp hL c hc
    (SSet.yonedaEquiv.symm y ≫ F) (by
      rw [Category.assoc, fatUndercategoryComparison_projection, hcy, SSet.yonedaEquiv_symm_zero,
        SSet.const_comp])
  let e' : (fatUndercategory p).Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))
      (F.app (op ⦋0⦌) y) := Edge.mk (SSet.yonedaEquiv e)
    (by rw [stdSimplex.yonedaEquiv_δ_comp])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, he₀, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  have he' : π'.app (op ⦋1⦌) e'.edge = (coneLegEdge c hcy l).edge := by
    change π'.app (op ⦋1⦌) (SSet.yonedaEquiv e) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, he₁]
  have ha' : π'.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) =
      (simplicialRightConeDiagram.app L ≫ c).app (op ⦋0⦌) l := by
    rw [← (coneLegEdge c hcy l).src_eq, ← he', ← (e'.map π').src_eq]
    rfl
  obtain ⟨a, ha, α, hα⟩ := exists_lift_of_equivalence_over
    (categoricalEquivalences_fatUndercategoryComparison p) hπ π'
    (fatUndercategoryComparison_projection p) e' (coneLegEdge c hcy l) ha' he'
  -- Restrict to the objects of `L` under `l`, and lift the restricted cone starting from `a`.
  obtain ⟨M, hMs, hM, ρ, hρ, m₀, hm₀, hm₀'⟩ :=
    exists_cofinal_initialVertex hC.isRegular hLs hL l
  let c' : simplicialRightCone M ⟶ C := simplicialRightConeFunctor.map ρ ≫ c
  have hc' : IsColimitDiagram c' :=
    (hρ.isColimitDiagram_reindex_iff c).2 hc
  have hdiag : simplicialRightConeDiagram.app M ≫ c' =
      ρ ≫ simplicialRightConeDiagram.app L ≫ c := by
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality]
    exact Category.assoc _ _ _
  have sq : CommSq (SSet.const a : (Δ[0] : SSet.{v}) ⟶ _) (SSet.const m₀) π
      (ρ ≫ simplicialRightConeDiagram.app L ≫ c) := ⟨by
    rw [SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const (ha.trans ?_)
    change _ = (simplicialRightConeDiagram.app L ≫ c).app (op ⦋0⦌) (ρ.app (op ⦋0⦌) m₀)
    rw [hm₀]⟩
  have : HasLiftingProperty (SSet.const m₀ : (Δ[0] : SSet.{v}) ⟶ M) π :=
    hm₀' π ((isLeftFibration_iff_leftFibrations π).1 hπ)
  let t : M ⟶ simplicialUndercategory p := sq.lift
  have ht : t ≫ π = ρ ≫ simplicialRightConeDiagram.app L ≫ c := sq.fac_right
  have hta : t.app (op ⦋0⦌) m₀ = a := by
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  obtain ⟨r, hrt, hrc, hr⟩ := exists_colimitDiagram_lift_of_isLeftFibration π hπ
    hM.isWeaklyContractible t c' (hdiag.trans ht.symm) hc'
  refine ⟨M, hMs, hM, r, hr, fun m ↦ ⟨ρ.app (op ⦋0⦌) m, ?_⟩, ?_⟩
  · have h := congrArg (fun f : M ⟶ C ↦ f.app (op ⦋0⦌) m) ((congrArg (· ≫ π) hrt).trans ht)
    exact h
  -- The lifted cone has apex equivalent to `y`, since both receive arrows from `a` over the leg.
  let z := r.app (op ⦋0⦌) (simplicialRightConeVertex M)
  have hz : simplicialRightConePoint.app M ≫ r = SSet.const z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact SSet.yonedaEquiv_comp _ _
  have hzy : π.app (op ⦋0⦌) z = π.app (op ⦋0⦌) y := by
    have h : (simplicialRightConePoint.app M ≫ r) ≫ π = simplicialRightConePoint.app L ≫ c := by
      refine (Category.assoc _ _ _).trans ((congrArg (simplicialRightConePoint.app M ≫ ·) hrc).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) ?_)))
      exact (simplicialRightConePoint.naturality ρ).symm.trans (Category.id_comp _)
    rw [hz, hcy, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  have hsrc : (simplicialRightConeDiagram.app M ≫ r).app (op ⦋0⦌) m₀ = a :=
    (congrArg (fun f : M ⟶ simplicialUndercategory p ↦ f.app (op ⦋0⦌) m₀) hrt).trans hta
  let leg := coneLegEdge r hz m₀
  have hleg : (leg.map π).edge = (coneLegEdge c hcy l).edge := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    refine (Category.assoc _ _ _).trans (congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hrc).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) ?_)))
    refine (simplicialRightConeFunctor.map_comp _ _).symm.trans
      (congrArg simplicialRightConeFunctor.map ?_)
    rw [SSet.const_comp, hm₀]
  let β : HomotopyCategory.mk a ⟶ HomotopyCategory.mk z :=
    eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫ HomotopyCategory.homMk leg
  obtain ⟨iz⟩ := nonempty_iso_of_isLeftFibration hπ β α
    (eqToIso (congrArg HomotopyCategory.mk hzy))
    ((map_homMk_eq_of_edge_eq leg (coneLegEdge c hcy l) hsrc hleg ha hzy).trans hα.symm)
  exact ⟨iz ≪≫ @asIso _ _ _ _ _ hg⟩

end Generation

/-! ### HTT Lemma 5.4.5.13, Proposition 5.4.5.15 and Corollary 5.4.5.16 -/

/-- **HTT Lemma 5.4.5.13.** Let `C` have small `κ`-filtered colimits, let `K` be `κ`-small, and let
`p : K ⟶ C` have `κ`-compact values. Then an object of `C_{p/}` whose image in `C` is `κ`-compact is
`κ`-compact. -/
theorem isKappaCompactObject_simplicialUndercategory {K C : SSet.{v}} {κ : Cardinal.{w}}
    (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{v, w, u} κ (p.app (op ⦋0⦌) k))
    (x : (simplicialUndercategory p) _⦋0⦌)
    (hx : IsKappaCompactObject.{v, w, u} κ
      ((simplicialUndercategoryProjection p).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{v, w, u} κ x := by
  let : C.Quasicategory := hC.quasicategory
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let : (fatUndercategory p).Quasicategory := quasicategory_fatUndercategory p
  let F := fatUndercategoryComparison p
  obtain ⟨g, hg₁, hg₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse F).1
    (categoricalEquivalences_fatUndercategoryComparison p)
  have hF : IsKappaCompactObject.{v, w, u} κ (F.app (op ⦋0⦌) x) := by
    apply isKappaCompactObject_fatUndercategory hC hK p hp
    have h := congrArg (fun f : simplicialUndercategory p ⟶ C ↦ f.app (op ⦋0⦌) x)
      (fatUndercategoryComparison_projection p)
    exact (show _ = _ from h) ▸ hx
  obtain ⟨i⟩ := nonempty_iso_homotopyCategory_of_areHomotopic
    ((areHomotopic_iff_functionSpaceIsoClass_eq (F ≫ g) (𝟙 _)).2 hg₁) x
  exact (isKappaCompactObject_of_categoricalEquivalences
    ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨F, hg₂, hg₁⟩) hF).of_iso i

/-- A compact apex of a small filtered colimit cone is a retract of an object of the diagram. -/
private theorem exists_retract_of_leg {X L : SSet.{v}} [X.Quasicategory] {κ : Cardinal.{w}}
    [FunctorToTypes.Small.{u} L] (hL : IsKappaFiltered L κ) (c : simplicialRightCone L ⟶ X)
    (hc : IsColimitDiagram c) {x : X _⦋0⦌} (hx : IsKappaCompactObject.{v, w, u} κ x)
    (i : HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex L)) ≅
      HomotopyCategory.mk x) :
    ∃ l : L _⦋0⦌, Nonempty (Retract (HomotopyCategory.mk x)
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app L ≫ c).app (op ⦋0⦌) l))) := by
  let y := c.app (op ⦋0⦌) (simplicialRightConeVertex L)
  have hy : simplicialRightConePoint.app L ≫ c = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨g, hg⟩ := homMk_surjective i.inv
  obtain ⟨l, T, h₀, h₁⟩ := hx.exists_triangle_along_filteredConeLeg hL c hc hy g
  let leg := coneLegEdge c hy l
  have d₀ : X.δ (0 : Fin 3) (SSet.yonedaEquiv T) = leg.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]
    rfl
  have d₁ : X.δ (1 : Fin 3) (SSet.yonedaEquiv T) = g.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let s : X.Edge x ((simplicialRightConeDiagram.app L ≫ c).app (op ⦋0⦌) l) :=
    Edge.mk (X.δ (2 : Fin 3) (SSet.yonedaEquiv T))
      ((ConcreteCategory.congr_hom (X.δ_comp_δ_self (i := (1 : Fin 2)))
        (SSet.yonedaEquiv T)).symm.trans
        ((congrArg (X.δ 1) d₁).trans g.src_eq))
      ((ConcreteCategory.congr_hom (X.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide))
        (SSet.yonedaEquiv T)).trans ((congrArg (X.δ 1) d₀).trans leg.src_eq))
  have hs : HomotopyCategory.homMk s ≫ HomotopyCategory.homMk leg = i.inv :=
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv T) rfl d₀ d₁)).trans hg
  exact ⟨l, ⟨{
    i := HomotopyCategory.homMk s
    r := HomotopyCategory.homMk leg ≫ i.hom
    retract := by rw [← Category.assoc, hs, i.inv_hom_id] }⟩⟩

/-- **HTT Proposition 5.4.5.15**, the compact objects. Let `C` be `τ`-accessible, let `K` be
`τ`-small, and let `p : K ⟶ C` have `τ`-compact values. An object of `C_{p/}` is `τ`-compact if and
only if its image in `C` is `τ`-compact. -/
theorem isKappaCompactObject_simplicialUndercategory_iff {K C : SSet.{v}} {τ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{v, u, u} C τ) (hK : HasCardinalLT K.N τ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{v, u, u} τ (p.app (op ⦋0⦌) k))
    (x : (simplicialUndercategory p) _⦋0⦌) :
    IsKappaCompactObject.{v, u, u} τ x ↔ IsKappaCompactObject.{v, u, u} τ
      ((simplicialUndercategoryProjection p).app (op ⦋0⦌) x) := by
  refine ⟨fun hx ↦ ?_, isKappaCompactObject_simplicialUndercategory hC.1 hK p hp x⟩
  let : C.Quasicategory := hC.1.quasicategory
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let π := simplicialUndercategoryProjection p
  obtain ⟨hCol, B, hBq, hBs, f, hf, hfc, hGen⟩ := hC
  obtain ⟨L, hLs, hL, d, c, hcd, hc, ⟨i⟩⟩ := hGen (π.app (op ⦋0⦌) x)
  obtain ⟨M, hMs, hM, r, hr, hrc, ⟨j⟩⟩ :=
    exists_colimitDiagram_undercategory hCol hK p hp x hLs hL c hc i
  obtain ⟨m, ⟨q⟩⟩ := exists_retract_of_leg hM r hr hx j
  obtain ⟨l, hl⟩ := hrc m
  refine IsKappaCompactObject.of_retract (q.map (mapHomotopyCategory π)) ?_
  change IsKappaCompactObject.{v, u, u} τ
    (π.app (op ⦋0⦌) ((simplicialRightConeDiagram.app M ≫ r).app (op ⦋0⦌) m))
  rw [hl, hcd]
  exact hfc (d.app (op ⦋0⦌) l)

/-- Undercategories `C_{p/}` of diagrams of bounded size in a locally small quasicategory `C` are
locally small. -/
theorem isLocallySmallQuasicategory_simplicialUndercategory {K C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C) :
    IsLocallySmallQuasicategory.{u, v} (simplicialUndercategory p) := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let π := simplicialUndercategoryProjection p
  intro x y
  let : Small.{u} (K _⦋0⦌) := small_of_hasCardinalLT_nondegenerate hK (op ⦋0⦌)
  let S : Set (C _⦋0⦌) := Set.range (p.app (op ⦋0⦌)) ∪
    Set.range (fun b : Bool ↦ π.app (op ⦋0⦌) (cond b x y))
  obtain ⟨X, hXq, hXs, j, hj, -, hlift⟩ := exists_essentiallySmall_undercategory hC hκ hK p S
    inferInstance fun k ↦ Or.inl ⟨k, rfl⟩
  have lift (b : Bool) : ∃ x' : X _⦋0⦌, j.app (op ⦋0⦌) x' = cond b x y := by
    obtain ⟨m, hm⟩ := hlift (SSet.const (cond b x y) : (Δ[0] : SSet.{v}) ⟶ _)
      fun t ↦ Or.inr ⟨b, by rw [const_app_zero]⟩
    refine ⟨SSet.yonedaEquiv m, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hm, SSet.yonedaEquiv_const]
  obtain ⟨x', hx⟩ := lift true
  obtain ⟨y', hy⟩ := lift false
  change j.app (op ⦋0⦌) x' = x at hx
  change j.app (op ⦋0⦌) y' = y at hy
  subst hx hy
  let : (rightMappingSpace x' y').KanComplex := rightMappingSpace_kanComplex x' y'
  let : (rightMappingSpace (j.app (op ⦋0⦌) x') (j.app (op ⦋0⦌) y')).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact isEssentiallySmallSpace_of_homotopyInverse (rightMappingSpaceMap j x' y')
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
      hj x' y') (essentiallySmall_rightMappingSpace hXs x' y')

/-- **HTT Proposition 5.4.5.15**, accessibility, for a locally small `C` in any universe. Let `C` be
`τ`-accessible, let `K` be `τ`-small, and let `p : K ⟶ C` have `τ`-compact values. Then `C_{p/}` is
`τ`-accessible. -/
theorem isKappaAccessibleQuasicategory_simplicialUndercategory {K C : SSet.{v}}
    [C.Quasicategory] {τ : Cardinal.{u}} (hLoc : IsLocallySmallQuasicategory.{u, v} C)
    (hC : IsKappaAccessibleQuasicategory.{v, u, u} C τ) (hK : HasCardinalLT K.N τ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{v, u, u} τ (p.app (op ⦋0⦌) k)) :
    IsKappaAccessibleQuasicategory.{v, u, u} (simplicialUndercategory p) τ := by
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  let π := simplicialUndercategoryProjection p
  have hπ : IsLeftFibration π := isLeftFibration_simplicialUndercategoryProjection p
  obtain ⟨hCol, B, hBq, hBs, f, hf, hfc, hGen⟩ := hC
  have hτ := hCol.isRegular.aleph0_le
  let : Small.{u} (B _⦋0⦌) := hBs (op ⦋0⦌)
  let : Small.{u} (K _⦋0⦌) := small_of_hasCardinalLT_nondegenerate hK (op ⦋0⦌)
  let S : Set (C _⦋0⦌) := Set.range (f.app (op ⦋0⦌)) ∪ Set.range (p.app (op ⦋0⦌))
  have hSc (s : C _⦋0⦌) (hs : s ∈ S) : IsKappaCompactObject.{v, u, u} τ s := by
    obtain ⟨b, rfl⟩ | ⟨k, rfl⟩ := hs
    · exact hfc b
    · exact hp k
  obtain ⟨B', hB'q, hB's, f', hf', hf'S, hlift⟩ := exists_small_model_undercategory hLoc hτ hK p S
    inferInstance fun k ↦ Or.inr ⟨k, rfl⟩
  have hCol' := hCol.of_isLeftFibration hπ
  refine ⟨hCol', B', hB'q, hB's, f', hf', fun b ↦
    isKappaCompactObject_simplicialUndercategory hCol hK p hp _ (hSc _ (hf'S b)), fun x ↦ ?_⟩
  obtain ⟨L, hLs, hL, d, c, hcd, hc, ⟨i⟩⟩ := hGen (π.app (op ⦋0⦌) x)
  obtain ⟨M, hMs, hM, r, hr, hrc, ⟨j⟩⟩ :=
    exists_colimitDiagram_undercategory hCol hK p hp x hLs hL c hc i
  obtain ⟨m, hm⟩ := hlift (simplicialRightConeDiagram.app M ≫ r) fun t ↦ by
    obtain ⟨l, hl⟩ := hrc t
    rw [hl, hcd]
    exact Or.inl ⟨d.app (op ⦋0⦌) l, rfl⟩
  obtain ⟨r', hr', hrr'⟩ := exists_homotopic_cone_of_base_homotopy r hm.symm
  obtain ⟨k⟩ := nonempty_iso_homotopyCategory_of_areHomotopic hrr' (simplicialRightConeVertex M)
  exact ⟨M, hMs, hM, m, r', hr', (isColimitDiagram_iff_of_areHomotopic hrr').1 hr,
    ⟨k.symm ≪≫ j⟩⟩

/-- **HTT Proposition 5.4.5.15.** Let `C` be `τ`-accessible, let `K` be `τ`-small, and let
`p : K ⟶ C` have `τ`-compact values. Then `C_{p/}` is `τ`-accessible, and an object of `C_{p/}` is
`τ`-compact if and only if its image in `C` is `τ`-compact. -/
theorem IsKappaAccessibleQuasicategory.simplicialUndercategory {K C : SSet.{u + 1}}
    {τ : Cardinal.{u}} (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ)
    (hK : HasCardinalLT K.N τ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ (p.app (op ⦋0⦌) k)) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u}
        (HigherToposTheory.simplicialUndercategory p) τ ∧
      ∀ x : (HigherToposTheory.simplicialUndercategory p) _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} τ x ↔ IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialUndercategoryProjection p).app (op ⦋0⦌) x) := by
  let : C.Quasicategory := hC.1.quasicategory
  exact ⟨isKappaAccessibleQuasicategory_simplicialUndercategory
    (locallySmall_of_isKappaAccessible hC) hC hK p hp,
    isKappaCompactObject_simplicialUndercategory_iff hC hK p hp⟩

/-- **HTT Proposition 5.4.5.15** with the printed hypotheses: `K` is `κ`-small for a cardinal `κ`
with `κ ≪ τ`. -/
theorem IsKappaAccessibleQuasicategory.simplicialUndercategory_of_hasSharpCardinalBound
    {K C : SSet.{u + 1}} {κ τ : Cardinal.{u}} (hκτ : HasSharpCardinalBound κ τ)
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ (p.app (op ⦋0⦌) k)) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u}
        (HigherToposTheory.simplicialUndercategory p) τ ∧
      ∀ x : (HigherToposTheory.simplicialUndercategory p) _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} τ x ↔ IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialUndercategoryProjection p).app (op ⦋0⦌) x) :=
  have : Fact τ.IsRegular := ⟨hC.1.isRegular⟩
  hC.simplicialUndercategory (hK.of_le hκτ.le) p hp

/-- **HTT Corollary 5.4.5.16.** If `C` is accessible and `p : K ⟶ C` is a small diagram, then
`C_{p/}` is accessible. -/
theorem IsAccessibleQuasicategory.simplicialUndercategory {K C : SSet.{u + 1}}
    (hC : IsAccessibleQuasicategory.{u, u + 1} C) [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsAccessibleQuasicategory.{u, u + 1} (HigherToposTheory.simplicialUndercategory p) := by
  obtain ⟨κ, hκ⟩ := hC.2
  let : Small.{u} (K _⦋0⦌) := inferInstance
  obtain ⟨σ, hσ, hσ₀, hKσ⟩ := exists_isKappaSmall_of_small K
  choose rank hrank _ hcompact using fun k : Shrink.{u} (K _⦋0⦌) ↦
    hκ.exists_compact_rank (p.app (op ⦋0⦌) ((equivShrink.{u} (K _⦋0⦌)).symm k))
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ (max σ (⨆ k, rank k)))
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hμτ : μ ≤ τ := (Cardinal.cantor μ).le.trans (Order.le_succ _)
  have hτ : τ.IsRegular := Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
  have hsharp : HasSharpCardinalBound κ τ := hasSharpCardinalBound_succ_two_pow
    ((le_max_left _ _).trans (le_max_right _ _)) hμ
  have hτC := hκ.of_hasSharpCardinalBound hτ hsharp
  have hKτ : HasCardinalLT K.N τ := hKσ.of_le
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hμτ)
  have hacc := (hτC.simplicialUndercategory hKτ p fun k ↦ by
    have h := (hcompact (equivShrink.{u} (K _⦋0⦌) k)).of_le hτ
      (((le_ciSup Cardinal.bddAbove_of_small _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hμτ)
    rwa [Equiv.symm_apply_apply] at h).1
  exact ⟨locallySmall_of_isKappaAccessible hacc, τ, hacc⟩

/-- The accessibility in **HTT Proposition 5.4.5.15** for the fat undercategory `C^{p/}`. The
description of the `τ`-compact objects is not stated here. -/
theorem IsKappaAccessibleQuasicategory.fatUndercategory {K C : SSet.{u + 1}}
    {τ : Cardinal.{u}} (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C τ)
    (hK : HasCardinalLT K.N τ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ (p.app (op ⦋0⦌) k)) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} (HigherToposTheory.fatUndercategory p) τ := by
  let : C.Quasicategory := hC.1.quasicategory
  let := quasicategory_simplicialUndercategory p
  let := quasicategory_fatUndercategory p
  exact isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences_fatUndercategoryComparison p) (hC.simplicialUndercategory hK p hp).1

/-- **HTT Corollary 5.4.5.16** for the fat undercategory `C^{p/}`. -/
theorem IsAccessibleQuasicategory.fatUndercategory {K C : SSet.{u + 1}}
    (hC : IsAccessibleQuasicategory.{u, u + 1} C) [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsAccessibleQuasicategory.{u, u + 1} (HigherToposTheory.fatUndercategory p) := by
  let : C.Quasicategory := hC.2.choose_spec.1.quasicategory
  let := quasicategory_simplicialUndercategory p
  let := quasicategory_fatUndercategory p
  exact (hC.simplicialUndercategory p).of_categoricalEquivalences
    (categoricalEquivalences_fatUndercategoryComparison p)

end

end HigherToposTheory
