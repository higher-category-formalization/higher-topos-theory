module

public import HigherToposTheory.Chapter3.MarkedMappingSpaces
public import LeanFormalizations.Quasicategories.LeftRightFibrations
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Maximal marking of right anodyne maps

The proof of [HTT Lemma 3.1.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=175)
(April 9, 2017, printed p. 157) uses the fact that maximal marking sends right
anodyne maps of simplicial sets to marked anodyne maps. We check the right
horns on marked cores of marked-anodyne right lifting maps, then transpose
lifts out of an arbitrary right anodyne map.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

private theorem horn_contains_edges {n : ℕ} (hn : 3 ≤ n) (i : Fin (n + 1))
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[n]) :
    SSet.yonedaEquiv e ∈ (horn n i).obj (op ⦋1⦌) := by
  apply (SSet.mem_horn_iff_notMem_range (SSet.yonedaEquiv e) i).2
  by_contra! h
  let vertices := Finset.univ.image fun k : Fin 2 ↦ SSet.yonedaEquiv e k
  have hsub : Finset.univ.erase i ⊆ vertices := by
    intro j hj
    have hj' := (Finset.mem_erase.1 hj).1
    obtain ⟨k, hk⟩ := h j hj'
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
  have hcard := Finset.card_le_card hsub
  have hv : vertices.card ≤ 2 := Finset.card_image_le.trans (by simp)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem comp_mem_of_degenerate_simplex_edge {n : ℕ} {X : MarkedSSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[n]) (σ : Δ[n] ⟶ X.obj)
    (he : SSet.yonedaEquiv e 0 = SSet.yonedaEquiv e 1) : e ≫ σ ∈ X.marked := by
  rw [stdSimplex_edge_eq_of_apply_eq e he, Category.assoc, Category.assoc]
  exact X.comp_vertex_mem _ _

private theorem rightHornLift_preserves_marking {X Y : MarkedSSet.{u}} {p : X ⟶ Y}
    (hp : markedAnodyne.rlp p) {n : ℕ} {i : Fin (n + 2)} (hi : 0 < i)
    (a : sharp.obj (Λ[n + 1, i] : SSet.{u}) ⟶ X)
    (b : sharp.obj (Δ[n + 1] : SSet.{u}) ⟶ Y)
    (σ : (Δ[n + 1] : SSet.{u}) ⟶ X.obj)
    (h₁ : (horn (n + 1) i).ι ≫ σ = a.hom) (h₂ : σ ≫ p.hom = b.hom)
    (hlast : i = Fin.last (n + 1) → finalEdge n ≫ σ ∈ X.marked)
    (e : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1]) : e ≫ σ ∈ X.marked := by
  obtain _ | _ | n := n
  · rcases stdSimplex_one_edge_cases e with hd | rfl
    · exact comp_mem_of_degenerate_simplex_edge e σ hd
    · have hfinal : finalEdge.{u} 0 = 𝟙 _ := by
        rw [finalEdge, ← stdSimplex.map_id]
        congr 1
        decide
      rw [← hfinal]
      exact hlast (Fin.eq_last_of_not_lt (by simpa using ne_of_gt hi))
  · have faceMarked (j : Fin 3) (hj : j ≠ i) : stdSimplex.δ j ≫ σ ∈ X.marked := by
      rw [← horn.ι_ι i j hj, Category.assoc, h₁]
      exact a.map_mem trivial
    have hmark : markedAnodyne (markSubcomplexToSharp (horn 2 i)) := by
      fin_cases i
      · exact (lt_irrefl _ hi).elim
      · exact markedAnodyne_markSubcomplexToSharp_horn_two_one
      · exact markedAnodyne_markSubcomplexToSharp_horn_two_two
    have missing := (hasLiftingProperty_markSubcomplexToSharp_horn_two_iff p i).1
      (hp _ hmark) σ faceMarked (by rw [Category.assoc, h₂]; exact b.map_mem trivial)
    have allFaces (j : Fin 3) : stdSimplex.δ j ≫ σ ∈ X.marked := by
      by_cases h : j = i
      · simpa only [h] using missing
      · exact faceMarked j h
    rcases stdSimplex_two_edge_cases e with hd | rfl | rfl | rfl
    · exact comp_mem_of_degenerate_simplex_edge e σ hd
    · exact allFaces 0
    · exact allFaces 1
    · exact allFaces 2
  · let e' : (Δ[1] : SSet.{u}) ⟶ (Λ[n + 2 + 1, i] : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv e, horn_contains_edges (by omega) i e⟩
    have he : e' ≫ (horn (n + 2 + 1) i).ι = e := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv e' = ⟨_, _⟩ from
        Equiv.apply_symm_apply _ _]
      rfl
    rw [← he, Category.assoc, h₁]
    exact a.map_mem trivial

private theorem hasLiftingProperty_sharp_rightHorn {X Y : MarkedSSet.{u}} {p : X ⟶ Y}
    (hp : markedAnodyne.rlp p) {n : ℕ} {i : Fin (n + 2)} (hi : 0 < i) :
    HasLiftingProperty (sharp.map (horn (n + 1) i).ι) p := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hsq : CommSq a.hom (horn (n + 1) i).ι p.hom b.hom :=
    ⟨congrArg Hom.hom sq.w⟩
  have fill : ∃ σ : (Δ[n + 1] : SSet.{u}) ⟶ X.obj,
      (horn (n + 1) i).ι ≫ σ = a.hom ∧ σ ≫ p.hom = b.hom ∧
        (i = Fin.last (n + 1) → finalEdge n ≫ σ ∈ X.marked) := by
    by_cases h : i = Fin.last (n + 1)
    · subst i
      let top : (stdSimplexFinalEdgeMarked n).comap (horn (n + 1) (Fin.last (n + 1))).ι ⟶ X :=
        ⟨a.hom, fun _ ↦ a.map_mem trivial⟩
      let bottom : stdSimplexFinalEdgeMarked n ⟶ Y :=
        ⟨b.hom, fun _ ↦ b.map_mem trivial⟩
      have sq' : CommSq top (lastHornInclusion n) p bottom := ⟨hom_ext hsq.w⟩
      obtain ⟨l⟩ := ((hp _ (markedAnodyne_lastHornInclusion n)).sq_hasLift sq').exists_lift
      exact ⟨l.l.hom, congrArg Hom.hom l.fac_left, congrArg Hom.hom l.fac_right,
        fun _ ↦ l.l.map_mem (Or.inl rfl)⟩
    · have hp' := (rlp_markedAnodyne_iff p).1 hp
      have lift := ((innerFibration_iff p.hom).1 hp'.innerFibration) _
        (horn_ι_mem_innerHornInclusions hi (Fin.lt_last_iff_ne_last.2 h))
      obtain ⟨l⟩ := (lift.sq_hasLift hsq).exists_lift
      exact ⟨l.l, l.fac_left, l.fac_right, fun e ↦ (h e).elim⟩
  obtain ⟨σ, h₁, h₂, hlast⟩ := fill
  exact ⟨⟨⟨⟨σ, fun {e} _ ↦ rightHornLift_preserves_marking hp hi a b σ h₁ h₂ hlast e⟩,
    hom_ext h₁, hom_ext h₂⟩⟩⟩

/-- A marked map induces a map on simplices all of whose edges are marked. -/
noncomputable def markedCoreMap {X Y : MarkedSSet.{u}} (p : X ⟶ Y) :
    (markedCore X : SSet.{u}) ⟶ (markedCore Y : SSet.{u}) :=
  sharpHomEquivMarkedCore _ _
    ((sharpHomEquivMarkedCore _ X).symm (𝟙 _) ≫ p)

@[reassoc]
theorem markedCoreMap_ι {X Y : MarkedSSet.{u}} (p : X ⟶ Y) :
    markedCoreMap p ≫ (markedCore Y).ι = (markedCore X).ι ≫ p.hom := by
  rw [markedCoreMap]
  rfl

/-- The simplicial subset of simplices whose edges are marked is functorial. -/
@[expose, reducible] noncomputable def markedCoreFunctor : MarkedSSet.{u} ⥤ SSet.{u} where
  obj X := markedCore X
  map := markedCoreMap
  map_id _ := by
    apply (cancel_mono (markedCore _).ι).1
    rw [markedCoreMap_ι, id_hom, Category.comp_id, Category.id_comp]
  map_comp _ _ := by
    apply (cancel_mono (markedCore _).ι).1
    rw [markedCoreMap_ι, Category.assoc, markedCoreMap_ι, markedCoreMap_ι_assoc,
      comp_hom]

/-- Maximal marking is left adjoint to taking the marked core. -/
noncomputable def sharpCoreAdjunction : sharp.{u} ⊣ markedCoreFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := sharpHomEquivMarkedCore
      homEquiv_naturality_left_symm f g := by
        apply hom_ext
        change (f ≫ g) ≫ _ = f ≫ g ≫ _
        exact Category.assoc _ _ _
      homEquiv_naturality_right f g := by
        apply (cancel_mono (markedCore _).ι).1
        change sharpHomEquivMarkedCore _ _ (f ≫ g) ≫ _ =
          (sharpHomEquivMarkedCore _ _ f ≫ markedCoreMap g) ≫ _
        rw [Category.assoc, markedCoreMap_ι, ← Category.assoc]
        rfl }

/-- Taking marked cores carries an actual pullback square to a simplicial pullback. -/
theorem isPullback_markedCoreMap {A B C D : MarkedSSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D} (pb : IsPullback f g h k) :
    IsPullback (markedCoreMap f) (markedCoreMap g) (markedCoreMap h) (markedCoreMap k) := by
  let := sharpCoreAdjunction.rightAdjoint_preservesLimits
  exact pb.map markedCoreFunctor

/-- A map with the right lifting property against marked anodyne maps induces a
right fibration on the marked cores. -/
theorem rightFibrations_markedCoreMap {X Y : MarkedSSet.{u}} {p : X ⟶ Y}
    (hp : markedAnodyne.rlp p) : rightFibrations (markedCoreMap p) := by
  rintro _ _ _ ⟨i, hi⟩
  exact (sharpCoreAdjunction.hasLiftingProperty_iff _ p).1
    (hasLiftingProperty_sharp_rightHorn hp hi)

/-- The maximal marking of a right anodyne map is marked anodyne
(the input for the proof of HTT Lemma 3.1.3.6). -/
theorem markedAnodyne_sharp_map_of_rightAnodyne {A B : SSet.{u}} {i : A ⟶ B}
    (hi : rightAnodyneExtensions i) : markedAnodyne (sharp.map i) := by
  apply (markedAnodyne_iff_llp_rlp _).2
  intro X Y p hp
  exact (sharpCoreAdjunction.hasLiftingProperty_iff i p).2
    (hi _ (rightFibrations_markedCoreMap hp))

end HigherToposTheory.MarkedSSet
