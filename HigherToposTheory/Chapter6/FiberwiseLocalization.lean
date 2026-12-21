module

public import HigherToposTheory.Chapter2.CartesianInitialObjects
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange
public import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter6.PullbackStableArrowClasses

/-!
# Fiberwise localizations along a Cartesian fibration

[HTT Lemmas 6.5.2.3 and 6.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=684),
April 9, 2017, printed pp. 666–667.

Throughout, `p : C ⟶ D` is a Cartesian fibration between ∞-categories, and the full subcategory
`C₀ = fullSubcategory C P` contains the source of each `p`-Cartesian edge whose target it contains.
For a vertex `d` of `D`, the strict fiber `C_d = C ×_D {d}` carries the full subcategory
`(C₀)_d` on the vertices whose image in `C` lies in `C₀`.

- **Lemma 6.5.2.3** (`IsCartesianFibration.isLocalizationMorphism_of_strictFiber`): an edge of
  `C_d` that exhibits its target as a `(C₀)_d`-localization of its source in `C_d` exhibits its
  image in `C` as a `C₀`-localization in `C`. Here `C₀` is the subcategory the book calls `𝒞′`,
  and the book writes its fiber as `𝒞⁰_D`. The printed statement ends with "a 𝒞-localization of
  𝒞", writing `𝒞` both for `𝒞′` and for the source object. The last line of the printed proof
  gives a `𝒞′`-localization of the source, which is what is proved here. The source erratum is
  [Hub #3085](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3085).
- **Lemma 6.5.2.4** (`IsCartesianFibration.isReflectiveSubcategory_of_strictFiber`): if each
  `(C₀)_d` is reflective in `C_d`, then `C₀` is reflective in `C`.

The proof follows the printed one. For a vertex `c` over `d`, the map `C_{c/} ⟶ D_{d/}` is a
Cartesian fibration whose Cartesian edges lie over `p`-Cartesian edges of `C`. This is the
undercategory form of Proposition 2.4.3.2 for Cartesian fibrations, which the Book proves directly
next to Proposition 4.3.1.14 (`isCartesianFibration_simplicialUndercategoryPostcomp`,
`isCartesianEdge_simplicialUndercategoryPostcomp_iff`). The closure hypothesis is used only once:
it shows that the restriction `(C₀)_{c/} ⟶ D_{d/}` is still a Cartesian fibration. Its strict
fiber over the identity vertex `id_d` is identified with `((C₀)_d)_{c/}` by an explicit
isomorphism of simplicial sets. Remark 5.2.7.7 makes the given edge initial there, `id_d` is
initial in `D_{d/}`, and Lemma 2.4.4.7 makes the edge initial in `(C₀)_{c/}`. Remark 5.2.7.7
again finishes. Lemma 6.5.2.4 then follows from Proposition 5.2.7.8 applied in each fiber and in
`C`.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Restricting a Cartesian fibration to a full subcategory closed under pullback -/

/-- Let `q : E ⟶ B` be a Cartesian fibration and `π : E ⟶ C` a map, and suppose the full
subcategory `C₀ = fullSubcategory C P` contains `π` of the source of every `q`-Cartesian edge
whose target it contains. Then the restriction of `q` to `E ×_C C₀` is a Cartesian fibration. -/
private theorem isCartesianFibration_pullback_fullSubcategory {E B C : SSet.{u}} {q : E ⟶ B}
    (hq : IsCartesianFibration q) (π : E ⟶ C) (P : ObjectProperty C.HomotopyCategory)
    (hP : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge q e →
      P (SSet.HomotopyCategory.mk ((e ≫ π).app (op ⦋0⦌) (iv 1))) →
        P (SSet.HomotopyCategory.mk ((e ≫ π).app (op ⦋0⦌) (iv 0)))) :
    IsCartesianFibration (pullback.fst π (fullSubcategory C P).ι ≫ q) := by
  let C₀ := fullSubcategory C P
  have pb : IsPullback (pullback.snd π C₀.ι) (pullback.fst π C₀.ι) C₀.ι π :=
    (IsPullback.of_hasPullback π C₀.ι).flip
  have hInnerFst : InnerFibration (pullback.fst π C₀.ι) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback pb
      ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι P)))
  have hInner : InnerFibration (pullback.fst π C₀.ι ≫ q) :=
    (innerFibration_iff _).2 (innerFibrations.comp_mem _ _
      ((innerFibration_iff _).1 hInnerFst) ((innerFibration_iff _).1 hq.innerFibration))
  refine ⟨hInner, fun g y hy ↦ ?_⟩
  obtain ⟨e, he₀, heg, he⟩ := hq.2 g (y ≫ pullback.fst π C₀.ι) (by rw [Category.assoc]; exact hy)
  have htarget : P (SSet.HomotopyCategory.mk ((e ≫ π).app (op ⦋0⦌) (iv 1))) := by
    have h₁ : e.app (op ⦋0⦌) (iv 1) = (pullback.fst π C₀.ι).app (op ⦋0⦌) (SSet.yonedaEquiv y) := by
      have h := congrArg SSet.yonedaEquiv he₀
      rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
        SSet.yonedaEquiv_comp] at h
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := π) (g := C₀.ι)) (op ⦋0⦌)) (SSet.yonedaEquiv y)
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply] at h₂
    change P (SSet.HomotopyCategory.mk (π.app (op ⦋0⦌) (e.app (op ⦋0⦌) (iv 1))))
    rw [h₁, h₂]
    exact (mem_fullSubcategory_obj_zero P _).1
      ((pullback.snd π C₀.ι).app (op ⦋0⦌) (SSet.yonedaEquiv y)).property
  have hrange : Subcomplex.range (e ≫ π) ≤ C₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact hP e he htarget
    · exact htarget
  let e' : (Δ[1] : SSet.{u}) ⟶ pullback π C₀.ι :=
    pullback.lift e (Subcomplex.lift (e ≫ π) hrange) (Subcomplex.lift_ι _ _).symm
  refine ⟨e', ?_, ?_, ?_⟩
  · apply (cancel_mono (pullback.fst π C₀.ι)).1
    rw [Category.assoc, pullback.lift_fst, he₀]
  · rw [← Category.assoc, pullback.lift_fst, heg]
  · refine isCartesianEdge_comp _ q e' (isCartesianEdge_of_isPullback pb e'
      (isCartesianEdge_fullSubcategory_ι P _)) ?_
    rw [pullback.lift_fst]
    exact he

/-! ### Undercategories over the base -/

/-- The change map `C_{x₀/} ⟶ D_{r/}` along a Cartesian fibration `p` is a Cartesian fibration,
and the image in `C` of each of its Cartesian edges is `p`-Cartesian. -/
private theorem isCartesianFibration_undercategoryChange {C D : SSet.{u}} {p : C ⟶ D}
    (hp : IsCartesianFibration p) (x₀ : (Δ[0] : SSet.{u}) ⟶ C) {r : (Δ[0] : SSet.{u}) ⟶ D}
    (h : 𝟙 _ ≫ x₀ ≫ p = r) :
    IsCartesianFibration (simplicialUndercategoryChange x₀ (𝟙 _) p h) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory x₀,
        IsCartesianEdge (simplicialUndercategoryChange x₀ (𝟙 _) p h) e →
          IsCartesianEdge p (e ≫ simplicialUndercategoryProjection x₀) := by
  have h' : x₀ ≫ p = r := by rw [← h, Category.id_comp]
  subst h'
  exact ⟨isCartesianFibration_simplicialUndercategoryPostcomp x₀ hp,
    fun e he ↦ (isCartesianEdge_simplicialUndercategoryPostcomp_iff x₀ hp e).1 he⟩

/-- The extension of the constant probe at `id_d` is constant at `d`. -/
private theorem homEquiv_const_idVertex {D T : SSet.{u}} (d : D _⦋0⦌) :
    (simplicialUndercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) T
      (SSet.const (simplicialUndercategoryIdVertex d))).val = SSet.const d := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from T),
    simplicialUndercategoryHomEquiv_naturality,
    simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv, simplicialUndercategoryIdVertex,
    Equiv.apply_symm_apply, SSet.comp_const]

/-- A map into `D_{d/}` whose extension is constant at `d` is constant at `id_d`. -/
private theorem eq_const_idVertex {D T : SSet.{u}} (d : D _⦋0⦌)
    (z : T ⟶ simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
    (hz : (simplicialUndercategoryHomEquiv _ T z).val = SSet.const d) :
    z = SSet.const (simplicialUndercategoryIdVertex d) := by
  apply (simplicialUndercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [hz, homEquiv_const_idVertex]

/-! ### The strict fiber of the restricted undercategory map -/

section FiberComparison

variable {C D : SSet.{u}} (p : C ⟶ D) (P : ObjectProperty C.HomotopyCategory) (d : D _⦋0⦌)

/-- The inclusion `C_d ⟶ C` of the strict fiber. -/
private abbrev fiberι : pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ⟶ C :=
  pullback.fst p (SSet.const d)

/-- The predicate on the strict fiber `C_d` cutting out `(C₀)_d`. -/
private abbrev fiberP :
    ObjectProperty (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory :=
  P.inverseImage (SSet.mapHomotopyCategory (fiberι p d))

private theorem const_fiberι_comp (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c) :
    𝟙 _ ≫ (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ p = SSet.const d := by
  subst hz
  rw [Category.id_comp, ← SSet.const_comp, Category.assoc, pullback.condition, ← Category.assoc,
    SSet.comp_const]

private theorem const_comp_fiberι (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c) :
    𝟙 _ ≫ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const d)) ≫ fiberι p d =
      SSet.const c := by
  rw [Category.id_comp, SSet.const_comp, hz]

/-- The map `(C_d)_{z/} ⟶ C_{c/}` induced by the fiber inclusion, where `c` is the image of `z`. -/
private abbrev fiberChange (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c) :
    simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const d)) ⟶
      simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
  simplicialUndercategoryChange _ (𝟙 _) (fiberι p d) (const_comp_fiberι p d z hz)

/-- The map `C_{c/} ⟶ D_{d/}` induced by `p`. -/
private abbrev baseChange (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c) :
    simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) :=
  simplicialUndercategoryChange _ (𝟙 _) p (const_fiberι_comp p d z hz)

/-- The restriction `(C₀)_{c/} ⟶ D_{d/}` of `C_{c/} ⟶ D_{d/}`. -/
private abbrev restrictedChange (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c) :
    localizationUndercategory C P c ⟶
      simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) :=
  pullback.fst _ _ ≫ baseChange p d z hz

private theorem homEquiv_fiberChange_baseChange
    (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c) {T : SSet.{u}}
    (y : T ⟶ simplicialUndercategory
      (SSet.const z : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const d))) :
    (simplicialUndercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) T
      (y ≫ fiberChange p d z hz ≫ baseChange p d z hz)).val = SSet.const d := by
  rw [← Category.assoc, simplicialUndercategoryHomEquiv_change,
    simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp, Category.assoc, pullback.condition, ← Category.assoc,
    SSet.comp_const]

/-- A map into the strict fiber lands in `(C₀)_d` when its image in `C` factors through `C₀`. -/
private theorem range_le_fiberFull {T : SSet.{u}}
    (g : T ⟶ pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
    (k : T ⟶ (fullSubcategory C P : SSet.{u}))
    (h : g ≫ fiberι p d = k ≫ (fullSubcategory C P).ι) :
    Subcomplex.range g ≤ fullSubcategory _ (fiberP p P d) := by
  apply range_le_fullSubcategory_of_vertices
  intro w
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) w
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h'
  change P ((SSet.mapHomotopyCategory (fiberι p d)).obj
    (SSet.HomotopyCategory.mk (g.app (op ⦋0⦌) w)))
  rw [SSet.mapHomotopyCategory_obj_mk, h']
  exact (mem_fullSubcategory_obj_zero P _).1 (k.app (op ⦋0⦌) w).property

/-- The inclusion `(C₀)_d ⟶ C₀`. -/
private def fiberFullMap :
    (fullSubcategory _ (fiberP p P d) : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}) :=
  Subcomplex.lift ((fullSubcategory _ (fiberP p P d)).ι ≫ fiberι p d) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv := (mem_fullSubcategory_obj_zero (fiberP p P d) v.val).1 v.property
    change P ((SSet.mapHomotopyCategory (fiberι p d)).obj
      (SSet.HomotopyCategory.mk v.val)) at hv
    rw [SSet.mapHomotopyCategory_obj_mk] at hv
    exact hv)

private theorem fiberFullMap_ι :
    fiberFullMap p P d ≫ (fullSubcategory C P).ι =
      (fullSubcategory _ (fiberP p P d)).ι ≫ fiberι p d :=
  Subcomplex.lift_ι _ _

private theorem fiberChange_mono (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c) :
    Mono (fiberChange p d z hz) := by
  refine ⟨fun {T} g h hgh ↦ ?_⟩
  apply (simplicialUndercategoryHomEquiv _ T).injective
  apply Subtype.ext
  have hext := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv _ T k).val) hgh
  rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at hext
  exact pullback.hom_ext hext (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map into `C_{c/}` whose image in `D_{d/}` is constant at `id_d` lifts to `(C_d)_{z/}`. -/
private def fiberUnderLift (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    {T : SSet.{u}} (y : T ⟶ simplicialUndercategory
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (hy : y ≫ baseChange p d z hz = SSet.const (simplicialUndercategoryIdVertex d)) :
    T ⟶ simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const d)) :=
  (simplicialUndercategoryHomEquiv _ T).symm
    ⟨pullback.lift (simplicialUndercategoryHomEquiv _ T y).val
      (stdSimplex.isTerminalObj₀.from _) (by
        have hext := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv _ T k).val) hy
        rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp, homEquiv_const_idVertex] at hext
        rw [hext, SSet.comp_const]), by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, (simplicialUndercategoryHomEquiv _ T y).property,
          SSet.const_comp]
        exact congrArg SSet.const hz.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem fiberUnderLift_comp (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    {T : SSet.{u}} (y : T ⟶ simplicialUndercategory
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))
    (hy : y ≫ baseChange p d z hz = SSet.const (simplicialUndercategoryIdVertex d)) :
    fiberUnderLift p d z hz y hy ≫ fiberChange p d z hz = y := by
  apply (simplicialUndercategoryHomEquiv _ T).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp, fiberUnderLift, Equiv.apply_symm_apply, pullback.lift_fst]

/-- The map `((C₀)_d)_{z/} ⟶ (C₀)_{c/}` lands in the strict fiber over `v = id_d`. -/
private def fiberIsoHom (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    (v : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hv : v = simplicialUndercategoryIdVertex d) :
    localizationUndercategory (pullback p (SSet.const d)) (fiberP p P d) z ⟶
      pullback (restrictedChange p P d z hz) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ fiberChange p d z hz) (pullback.snd _ _ ≫ fiberFullMap p P d)
      (by
        simp only [Category.assoc, simplicialUndercategoryChange_projection, fiberFullMap_ι]
        rw [← Category.assoc, pullback.condition, Category.assoc]))
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [SSet.comp_const, hv]
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ baseChange p d z hz = _
      rw [pullback.lift_fst_assoc, Category.assoc]
      exact eq_const_idVertex d _ (homEquiv_fiberChange_baseChange p d z hz _))

private theorem fiberIsoHom_fst_fst (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    (v : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hv : v = simplicialUndercategoryIdVertex d) :
    fiberIsoHom p P d z hz v hv ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ fiberChange p d z hz := by
  rw [fiberIsoHom, pullback.lift_fst_assoc, pullback.lift_fst]

private theorem fiberIsoY_comp (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    (v : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hv : v = simplicialUndercategoryIdVertex d) :
    (pullback.fst (restrictedChange p P d z hz) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫
      pullback.fst _ _) ≫ baseChange p d z hz =
        SSet.const (simplicialUndercategoryIdVertex d) := by
  have h := pullback.condition (f := restrictedChange p P d z hz)
    (g := (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _))
  rw [SSet.comp_const] at h
  exact (Category.assoc _ _ _).trans (h.trans (by rw [hv]))

/-- The lift to `(C_d)_{z/}` of the projection of the strict fiber to `C_{c/}`. -/
private def fiberIsoInvLift (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    (v : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hv : v = simplicialUndercategoryIdVertex d) :
    pullback (restrictedChange p P d z hz) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ⟶
      simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const d)) :=
  fiberUnderLift p d z hz _ (fiberIsoY_comp p P d z hz v hv)

private theorem fiberIsoInvLift_comp (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    (v : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hv : v = simplicialUndercategoryIdVertex d) :
    fiberIsoInvLift p P d z hz v hv ≫ fiberChange p d z hz = pullback.fst _ _ ≫ pullback.fst _ _ :=
  fiberUnderLift_comp p d z hz _ _

/-- The inverse of `fiberIsoHom`. -/
private def fiberIsoInv (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    (v : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hv : v = simplicialUndercategoryIdVertex d) :
    pullback (restrictedChange p P d z hz) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ⟶
      localizationUndercategory (pullback p (SSet.const d)) (fiberP p P d) z :=
  pullback.lift (fiberIsoInvLift p P d z hz v hv)
    (Subcomplex.lift (fiberIsoInvLift p P d z hz v hv ≫ simplicialUndercategoryProjection _)
      (range_le_fiberFull p P d _ (pullback.fst _ _ ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← simplicialUndercategoryChange_projection (SSet.const z) (𝟙 _)
          (fiberι p d) (const_comp_fiberι p d z hz), ← Category.assoc, fiberIsoInvLift_comp,
          Category.assoc, Category.assoc, pullback.condition])))
    (Subcomplex.lift_ι _ _).symm

/-- `((C₀)_d)_{z/}` is the strict fiber of `(C₀)_{c/} ⟶ D_{d/}` over `id_d`. -/
private def fiberIso (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {c : C _⦋0⦌} (hz : (fiberι p d).app (op ⦋0⦌) z = c)
    (v : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (hv : v = simplicialUndercategoryIdVertex d) :
    localizationUndercategory (pullback p (SSet.const d)) (fiberP p P d) z ≅
      pullback (restrictedChange p P d z hz) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) where
  hom := fiberIsoHom p P d z hz v hv
  inv := fiberIsoInv p P d z hz v hv
  hom_inv_id := by
    have := fiberChange_mono p d z hz
    apply (cancel_mono (pullback.fst _ _ ≫ fiberChange p d z hz)).1
    rw [Category.id_comp, Category.assoc, fiberIsoInv, pullback.lift_fst_assoc,
      fiberIsoInvLift_comp, fiberIsoHom_fst_fst]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply (cancel_mono (pullback.fst _ _)).1
      rw [Category.id_comp, Category.assoc, Category.assoc, fiberIsoHom_fst_fst, fiberIsoInv,
        pullback.lift_fst_assoc, fiberIsoInvLift_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end FiberComparison

/-! ### HTT Lemmas 6.5.2.3 and 6.5.2.4 -/

/-- **HTT Lemma 6.5.2.3**
([April 9, 2017, printed p. 666](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=684)).
Take a Cartesian fibration `p : C ⟶ D` between ∞-categories and `C₀ = fullSubcategory C P`, where
the source of each `p`-Cartesian edge lies in `C₀` when its target does. Let `f` be an edge of the
strict fiber `C_d = C ×_D {d}` exhibiting its target as a `(C₀)_d`-localization of its source,
where `(C₀)_d` is the full subcategory of `C_d` on the vertices whose image lies in `C₀`. Then the
image of `f` in `C` exhibits its target as a `C₀`-localization of its source. This corrects a
misprint in the printed conclusion, recorded in the module documentation and in
[Hub #3085](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3085). -/
theorem IsCartesianFibration.isLocalizationMorphism_of_strictFiber {C D : SSet.{u}}
    [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p)
    (P : ObjectProperty C.HomotopyCategory)
    (hP : ∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge p e →
      P (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 1))) →
        P (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 0))))
    (d : D _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
    (hf : IsLocalizationMorphism
      (P.inverseImage (SSet.mapHomotopyCategory (pullback.fst p (SSet.const d)))) f) :
    IsLocalizationMorphism P (f ≫ pullback.fst p (SSet.const d)) := by
  let := hp.innerFibration
  have : C.Quasicategory := SSet.quasicategory_of_innerFibration p
  have : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const d))
  have : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hd' := hf.1
  have hd : P (SSet.HomotopyCategory.mk
      ((f ≫ pullback.fst p (SSet.const d)).app (op ⦋0⦌) (iv 1))) := by
    change P ((SSet.mapHomotopyCategory (fiberι p d)).obj
      (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (iv 1)))) at hd'
    rwa [SSet.mapHomotopyCategory_obj_mk] at hd'
  have hB := (isLocalizationMorphism_iff_isInitial _ f hd').1 hf
  rw [isLocalizationMorphism_iff_isInitial P _ hd]
  let z := f.app (op ⦋0⦌) (iv 0)
  have hz : (fiberι p d).app (op ⦋0⦌) z =
      (f ≫ pullback.fst p (SSet.const d)).app (op ⦋0⦌) (iv 0) := rfl
  let p' := restrictedChange p P d z hz
  -- The closure hypothesis makes the restriction `(C₀)_{c/} ⟶ D_{d/}` a Cartesian fibration.
  have hp' : IsCartesianFibration p' := by
    have hU := isCartesianFibration_undercategoryChange hp _ (const_fiberι_comp p d z hz)
    exact isCartesianFibration_pullback_fullSubcategory hU.1 _ P
      fun e he h₁ ↦ hP _ (hU.2 e he) h₁
  let a := localizationUndercategoryVertex P (f ≫ pullback.fst p (SSet.const d)) hd
  have ha := localizationUndercategoryVertex_fst P (f ≫ pullback.fst p (SSet.const d)) hd
  -- The image of `f` in `D_{d/}` is `id_d`, which is initial there.
  have hv : p'.app (op ⦋0⦌) a = simplicialUndercategoryIdVertex d := by
    have h₁ : (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) ≫ p' =
        SSet.const (simplicialUndercategoryIdVertex d) := by
      change (SSet.const a ≫ pullback.fst _ _) ≫ baseChange p d z hz = _
      rw [ha]
      apply eq_const_idVertex
      rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
        pullback.condition]
      simp only [SSet.comp_const]
    rw [SSet.const_comp] at h₁
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h₁
  have hbase : LeanFormalizations.Quasicategories.IsInitial _ (p'.app (op ⦋0⦌) a) :=
    hv ▸ isInitial_simplicialUndercategoryIdVertex d
  -- The strict fiber over `id_d` is `((C₀)_d)_{z/}`, in which `f` is initial.
  let e := fiberIso p P d z hz (p'.app (op ⦋0⦌) a) hv
  let b := localizationUndercategoryVertex (fiberP p P d) f hd'
  have hvert' : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ _) ≫ e.hom =
      SSet.const (strictFiberVertex p' a rfl) := by
    apply pullback.hom_ext
    · rw [SSet.const_comp (strictFiberVertex p' a rfl), strictFiberVertex_fst]
      apply (cancel_mono (pullback.fst _ _)).1
      rw [Category.assoc, Category.assoc]
      change SSet.const b ≫ fiberIsoHom p P d z hz _ hv ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
      rw [fiberIsoHom_fst_fst, ← Category.assoc, localizationUndercategoryVertex_fst, ha]
      apply (simplicialUndercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hvert : e.hom.app (op ⦋0⦌) b = strictFiberVertex p' a rfl := by
    have h := congrArg SSet.yonedaEquiv hvert'
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  have hfib : LeanFormalizations.Quasicategories.IsInitial
      (pullback p' (SSet.const (p'.app (op ⦋0⦌) a))) (strictFiberVertex p' a rfl) :=
    hvert ▸ isInitial_of_iso e hB
  exact hp'.isInitial_of_isInitial_strictFiber a hbase hfib

/-- **HTT Lemma 6.5.2.4**
([April 9, 2017, printed p. 667](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=685)).
Take a Cartesian fibration `p : C ⟶ D` between ∞-categories and `C₀ = fullSubcategory C P`, where
the source of each `p`-Cartesian edge lies in `C₀` when its target does. If for every vertex `d`
of `D` the full subcategory `(C₀)_d` of the strict fiber `C_d = C ×_D {d}` on the vertices whose
image lies in `C₀` is reflective, then `C₀` is reflective in `C`. -/
theorem IsCartesianFibration.isReflectiveSubcategory_of_strictFiber {C D : SSet.{u}}
    [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p)
    (P : ObjectProperty C.HomotopyCategory)
    (hP : ∀ e : (Δ[1] : SSet.{u}) ⟶ C, IsCartesianEdge p e →
      P (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 1))) →
        P (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 0))))
    (hfib : ∀ d : D _⦋0⦌, IsReflectiveSubcategory
      (P.inverseImage (SSet.mapHomotopyCategory
        (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))))) :
    IsReflectiveSubcategory P := by
  let := hp.innerFibration
  have : C.Quasicategory := SSet.quasicategory_of_innerFibration p
  rw [isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism]
  intro c
  let d := p.app (op ⦋0⦌) c
  have : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const d))
  obtain ⟨f, hf₀, hf⟩ := (isReflectiveSubcategory_iff_forall_exists_isLocalizationMorphism _).1
    (hfib d) (strictFiberVertex p c rfl)
  refine ⟨f ≫ pullback.fst p (SSet.const d), ?_,
    hp.isLocalizationMorphism_of_strictFiber P hP d f hf⟩
  change (pullback.fst p (SSet.const d)).app (op ⦋0⦌) (f.app (op ⦋0⦌) (iv 0)) = c
  rw [hf₀, strictFiberVertex_fst]

end

end HigherToposTheory
