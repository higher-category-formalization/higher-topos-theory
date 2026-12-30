module

import HigherToposTheory.Chapter7.HomotopyCategorySheavesPullback
import HigherToposTheory.Chapter7.InfinityToposPoints
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Points of a topos of sheaves and the homotopy category

An example for HTT Remark 7.2.1.16 with `HigherToposTheory.Chapter7.HomotopyCategorySheaves`.

Let `c` be an object of a small ∞-category `C`. Evaluation of presheaves at `c` is the inverse image
of a geometric morphism from the ∞-topos `P(Δ⁰)` of spaces to `P(C)`, a point of `P(C)`. For a class
`W` of objects of `C`, let a sieve on `x` be covering if it contains all morphisms `w ⟶ x` with `w`
in `W`. We show that the point `c` lies in `Shv(C)` exactly when `c` is a retract in `hC` of an
object of `W`. By HTT Remark 7.2.1.16 this is also the condition for the image of the point in
`P(N(hC))` to lie in `Shv(N(hC))`. For `C = Δ¹` and `W = {0}` the point `0` lies in `Shv(C)` and the
point `1` does not.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CoveringSievePlus (restrict)
open HigherToposTheory.HomotopyCategorySheaves HigherToposTheory.SieveSubobjects
open HigherToposTheory.SiteSheaves (sheavesOnSite)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.HomotopyCategorySheaves

section Point

variable {C : SSet.{u}} [C.Quasicategory]

local instance : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0

/-- The object `c` of `C` as a functor from the point. -/
abbrev pointAt (c : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c

/-- Morphisms from the representable presheaf of the point to the restriction of `F` to `c` are the
same as morphisms `j(c) ⟶ F`. -/
theorem exists_pointUnit (c : C _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ∃ z : (HomotopyCategory.mk (printedYonedaVertex v) : (presheaves Δ[0]).HomotopyCategory) ⟶
        HomotopyCategory.mk ((restrict (pointAt c)).app (op ⦋0⦌) (printedYonedaVertex c)),
      ∀ F : (presheaves C) _⦋0⦌,
        (∀ g, ∃ h : (presheaves C).Edge (printedYonedaVertex c) F,
          z ≫ homMk (h.map (restrict (pointAt c))) = g) ∧
        ∀ h h' : (presheaves C).Edge (printedYonedaVertex c) F,
          z ≫ homMk (h.map (restrict (pointAt c))) = z ≫ homMk (h'.map (restrict (pointAt c))) →
            homMk h = homMk h' := by
  obtain ⟨η, -, hη⟩ := exists_restrictionUnit (pointAt c)
  have hv : (pointAt c).app (op ⦋0⦌) v = c := by simp [pointAt]
  generalize hf : pointAt c = f at η hη hv ⊢
  subst hv
  exact ⟨η v, hη v⟩

/-- The restriction to `c` of the monomorphism `m : U ⟶ j(d)` corresponding to a sieve `T` is an
equivalence exactly when `T` contains all morphisms `c ⟶ d`. -/
theorem isIso_restrict_iff (c : C _⦋0⦌) {d : C _⦋0⦌} (T : Sieve (HomotopyCategory.mk d))
    {U : (presheaves C) _⦋0⦌} {m : (presheaves C).Edge U (printedYonedaVertex d)}
    (hm : IsMonomorphism m) (hT : ∀ (x : C _⦋0⦌) (e : Edge x d), T.arrows (homMk e) ↔
      ∃ k, k ≫ homMk m = homMk (yonedaEdge e)) :
    IsIso (homMk (m.map (restrict (pointAt c)))) ↔ ∀ e : Edge c d, T.arrows (homMk e) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨z, hz⟩ := exists_pointUnit c v
  have hmap {x y w : (presheaves C) _⦋0⦌} {a : Edge x y} {b : Edge y w} {t : Edge x w}
      (h : homMk a ≫ homMk b = homMk t) : homMk (a.map (restrict (pointAt c))) ≫
        homMk (b.map (restrict (pointAt c))) = homMk (t.map (restrict (pointAt c))) :=
    ((mapHomotopyCategory (restrict (pointAt c))).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (restrict (pointAt c))).map h)
  constructor
  · rintro ⟨l, -, hl⟩ e
    refine (hT c e).2 ?_
    obtain ⟨k, hk⟩ := (hz U).1 (z ≫ homMk ((yonedaEdge e).map (restrict (pointAt c))) ≫ l)
    obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom (homMk k ≫ homMk m)
    refine ⟨homMk k, ht.symm.trans ((hz _).2 t (yonedaEdge e) ?_)⟩
    refine (congrArg (z ≫ ·) (hmap ht.symm).symm).trans ?_
    rw [← Category.assoc, hk, Category.assoc, Category.assoc, hl, Category.comp_id]
    rfl
  · intro h
    have hm' := isMonomorphism_restrict (pointAt c) hm
    obtain ⟨k, hk⟩ := exists_factorization_of_yoneda hm' (𝟙 _) fun x g ↦ by
      obtain rfl : v = x := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      obtain ⟨a, rfl⟩ := (hz _).1 g
      obtain ⟨e, he⟩ := exists_homMk_yonedaEdge_eq (homMk a)
      obtain ⟨k, hk⟩ := (hT c e).1 (h e)
      obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom k
      refine ⟨z ≫ homMk (k.map (restrict (pointAt c))), ?_⟩
      rw [Category.comp_id, Category.assoc]
      exact congrArg (z ≫ ·) (hmap (hk.trans he))
    exact ⟨k, hm'.homMk_cancel (by rw [Category.assoc, hk, Category.comp_id, Category.id_comp]), hk⟩

/-- For a class `W` of objects, the topology on `hC` in which a sieve on `x` is covering if it
contains all morphisms `w ⟶ x` with `w` in `W`. -/
def ordinaryTopology (W : ObjectProperty C.HomotopyCategory) :
    GrothendieckTopology C.HomotopyCategory where
  sieves x := {T | ∀ ⦃w⦄ (f : w ⟶ x), W w → T f}
  top_mem' _ _ _ _ := trivial
  pullback_stable' _ _ _ g hT _ f hw := hT (f ≫ g) hw
  transitive' _ _ hS T hT _ f hw := by simpa using hT (hS f hw) (𝟙 _) hw

/-- The topology on the ∞-category `C` given by a class `W` of objects. -/
noncomputable def topology (W : ObjectProperty C.HomotopyCategory) :
    InfinityGrothendieckTopology C :=
  (infinityGrothendieckTopologyEquivHomotopy C).symm (ordinaryTopology W)

theorem mem_topology_iff (W : ObjectProperty C.HomotopyCategory) {x : C _⦋0⦌}
    (T : Sieve (HomotopyCategory.mk x)) : sieveEquivObjectSieve x T ∈ (topology W).sieves x ↔
      ∀ ⦃w⦄ (f : w ⟶ HomotopyCategory.mk x), W w → T f := by
  have h : T ∈ infinityGrothendieckTopologyEquivHomotopy C (topology W) (HomotopyCategory.mk x) ↔
      T ∈ ordinaryTopology W (HomotopyCategory.mk x) := by
    rw [topology, Equiv.apply_symm_apply]
  exact h

variable (W : ObjectProperty C.HomotopyCategory) (c : C _⦋0⦌)
  {p : presheaves (Δ[0] : SSet.{u}) ⟶ presheaves C}
  (hp : IsQuasicategoryLeftAdjoint (restrict (pointAt c)) p)

/-- The object `c` is a retract in `hC` of an object of `W`. -/
def IsRetractOf : Prop :=
  ∃ (w : C.HomotopyCategory) (i : HomotopyCategory.mk c ⟶ w) (r : w ⟶ HomotopyCategory.mk c),
    W w ∧ i ≫ r = 𝟙 _

include hp in
/-- The point of `P(C)` given by `c` lies in `Shv(C)` exactly when `c` is a retract of an object
of `W`. -/
theorem range_le_sheavesOnSite_topology_iff :
    Subcomplex.range p ≤ sheavesOnSite (topology W) ↔ IsRetractOf W c := by
  rw [range_le_sheavesOnSite_iff _ hp]
  constructor
  · intro h
    let T : Sieve (HomotopyCategory.mk c) :=
      { arrows := fun x f ↦ ∃ (w : C.HomotopyCategory) (i : x ⟶ w) (r : w ⟶ _), W w ∧ i ≫ r = f
        downward_closed := by
          rintro x y _ ⟨w, i, r, hw, rfl⟩ g
          exact ⟨w, g ≫ i, r, hw, Category.assoc _ _ _⟩ }
    obtain ⟨U, m, hm, hT⟩ := exists_isMonomorphism_forall_iff T
    have h₁ := h c T ((mem_topology_iff W T).2 fun w f hw ↦ ⟨w, 𝟙 w, f, hw, Category.id_comp _⟩)
      U m hm hT
    have h₂ := (isIso_restrict_iff c T hm hT).1 h₁ (Edge.id c)
    rwa [HomotopyCategory.homMk_id] at h₂
  · rintro ⟨w, i, r, hw, hir⟩ d T hT U m hm hT'
    refine (isIso_restrict_iff c T hm hT').2 fun e ↦ ?_
    have h := T.downward_closed ((mem_topology_iff W T).1 hT (r ≫ homMk e) hw) i
    rwa [← Category.assoc, hir, Category.id_comp] at h

include hp in
/-- The image of the point `c` in `P(N(hC))` lies in `Shv(N(hC))` under the same condition. -/
theorem range_comp_le_sheavesOnSite_iff
    {R : presheaves C ⟶ presheaves (nerve C.HomotopyCategory)}
    (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve C)) R) :
    Subcomplex.range (p ≫ R) ≤ sheavesOnSite (nerveTopology (topology W)) ↔ IsRetractOf W c :=
  (range_le_sheavesOnSite_iff_comp _
    (isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves (Δ[0] : SSet.{u}))))
    (isGeometricMorphism_of_restrict hp) hR).symm.trans
      (range_le_sheavesOnSite_topology_iff W c hp)

end Point

/-! ### The two points of the interval -/

/-- The object `i` of the ∞-category `Δ¹`, written as the nerve of `Fin 2`. -/
abbrev vertex (i : Fin 2) : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ i

/-- The class consisting of the object `0`. -/
def zeroClass : ObjectProperty (nerve (Fin 2)).HomotopyCategory :=
  fun x ↦ x = HomotopyCategory.mk (vertex 0)

theorem isRetractOf_zero : IsRetractOf zeroClass (vertex 0) :=
  ⟨_, 𝟙 _, 𝟙 _, rfl, Category.comp_id _⟩

theorem not_isRetractOf_one : ¬ IsRetractOf zeroClass (vertex 1) := by
  rintro ⟨_, i, -, rfl, -⟩
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom i
  change Edge (vertex 1) (vertex 0) at e
  have h : e.edge.obj 0 ≤ e.edge.obj 1 := leOfHom (e.edge.map' 0 1)
  have h₁ : e.edge.obj 0 = 1 := congrArg (fun x : ComposableArrows (Fin 2) 0 ↦ x.obj 0) e.src_eq
  have h₀ : e.edge.obj 1 = 0 := congrArg (fun x : ComposableArrows (Fin 2) 0 ↦ x.obj 0) e.tgt_eq
  rw [h₁, h₀] at h
  exact absurd h (by decide)

/-- For the topology on `Δ¹` in which `0 ⟶ 1` covers `1`, exactly one of the two points of `P(Δ¹)`
gives a point of the sheaves on the homotopy category. By `range_le_sheavesOnSite_iff_comp` it is also
the only one of the two that takes values in the sheaves on `Δ¹`. -/
theorem points_interval {p₀ p₁ : presheaves (Δ[0] : SSet.{0}) ⟶ presheaves (nerve (Fin 2))}
    (h₀ : IsQuasicategoryLeftAdjoint (restrict (pointAt (vertex 0))) p₀)
    (h₁ : IsQuasicategoryLeftAdjoint (restrict (pointAt (vertex 1))) p₁)
    {R : presheaves (nerve (Fin 2)) ⟶ presheaves (nerve (nerve (Fin 2)).HomotopyCategory)}
    (hR : IsQuasicategoryLeftAdjoint (restrict (toNerve _)) R) :
    Subcomplex.range (p₀ ≫ R) ≤ sheavesOnSite (nerveTopology (topology zeroClass)) ∧
      ¬ Subcomplex.range (p₁ ≫ R) ≤ sheavesOnSite (nerveTopology (topology zeroClass)) :=
  ⟨(range_comp_le_sheavesOnSite_iff _ _ h₀ hR).2 isRetractOf_zero,
    fun h ↦ not_isRetractOf_one ((range_comp_le_sheavesOnSite_iff _ _ h₁ hR).1 h)⟩


end HigherToposTheory.Examples.HomotopyCategorySheaves
