module

public import HigherToposTheory.Chapter3.MarkedAnodyneLeftBaseChange
public import HigherToposTheory.Chapter3.MarkedPrismBaseChange
public import HigherToposTheory.Chapter3.MarkedPullbackColimits
public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter1.SimplicialCones
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all HigherToposTheory.Chapter3.MarkedAnodyneLeftBaseChange

/-!
# Marked anodyne maps restricted to the final fiber of a map to `Δ¹`

Let `c : D ⟶ Δ¹` be a map of simplicial sets and let `ι : E ⟶ D` be the
inclusion of the strict fiber over the final vertex `1`. Pulling back along the
maximally marked map `ι♯` carries marked anodyne maps over `D♯` to marked
anodyne maps. For a simplex `Δⁿ ⟶ D` whose initial vertex lies over `1`, the
whole simplex lies over `1` and the pullback is the original generator. If the
initial vertex lies over `0`, then the part over `1` avoids the initial vertex
and therefore lies in every horn other than the initial one. Kan generators and
the composition generator use that `ι` is a left fibration.

This is the base-change input of the proof of
[HTT Proposition 3.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=236)
(April 9, 2017, printed p. 218): the left-cone base inclusion `K ⊆ K◁` is the
fiber of the join coordinate over `1`.
-/

public section

open CategoryTheory Limits MorphismProperty SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The final endpoint of the walking arrow is a left fibration. Its left horn
lifts because the initial vertex of the simplex is already at the final endpoint. -/
theorem leftFibrations_finalEndpoint :
    leftFibrations (SSet.stdSimplex.δ.{u} (0 : Fin 2)) := by
  rw [SSet.stdSimplex.δ_zero_eq_const]
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      apply (mem_horn_iff_notMem_range _ i).2
      refine ⟨Fin.last (n + 1), (ne_of_lt hi).symm, ?_⟩
      rintro ⟨j, hj⟩
      have h := congrArg Fin.val hj
      change (0 : ℕ) = n + 1 at h
      omega⟩
  have hb : (b.app (op ⦋0⦌) v.val) 0 = 1 := by
    have h := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) h).symm
  have ht : SSet.yonedaEquiv b 0 = 1 := by
    have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv b)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
    rw [Equiv.symm_apply_apply] at h
    exact (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) h).symm.trans hb
  refine CommSq.HasLift.mk' ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
  rw [SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  change (1 : Fin 2) = SSet.yonedaEquiv b j
  exact (((stdSimplex.monotone_apply _ (Fin.zero_le j)).trans' ht.ge).antisymm' (Fin.le_last _)).symm

/-- A map from a standard simplex to `Δ¹` evaluates on simplices through its
underlying monotone map. -/
theorem stdSimplex_app_apply {n d : ℕ} (β : (Δ[n] : SSet.{u}) ⟶ Δ[1]) (y : Δ[n] _⦋d⦌)
    (k : Fin (d + 1)) : (β.app _ y) k = SSet.yonedaEquiv β (y k) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply β]
  rfl

/-- If a map to `Δⁿ` lands over the final vertex of `Δ¹` while the initial
vertex of `Δⁿ` lies over `0`, then it misses the initial vertex. -/
theorem apply_ne_zero_of_comp_eq_const {n : ℕ} {P : SSet.{u}} (g : P ⟶ Δ[n])
    (β : (Δ[n] : SSet.{u}) ⟶ Δ[1])
    (h : g ≫ β = SSet.const (stdSimplex.obj₀Equiv.symm 1)) (h0 : SSet.yonedaEquiv β 0 = 0)
    {d : ℕ} (x : P _⦋d⦌) (k : Fin (d + 1)) : (g.app _ x) k ≠ 0 := by
  intro hk
  have h1 := congrArg (fun y : (Δ[1] : SSet.{u}) _⦋d⦌ ↦ y k)
    (ConcreteCategory.congr_hom (congr_app h (op ⦋d⦌)) x)
  change (β.app _ (g.app _ x)) k = (1 : Fin 2) at h1
  rw [stdSimplex_app_apply, hk, h0] at h1
  exact absurd h1 (by decide)

/-- Under the same hypotheses, the map factors through every horn other than
the initial one. -/
theorem range_le_horn_of_comp_eq_const {n : ℕ} {P : SSet.{u}} (g : P ⟶ Δ[n])
    (β : (Δ[n] : SSet.{u}) ⟶ Δ[1])
    (h : g ≫ β = SSet.const (stdSimplex.obj₀Equiv.symm 1)) (h0 : SSet.yonedaEquiv β 0 = 0)
    (i : Fin (n + 1)) (hi : i ≠ 0) : Subcomplex.range g ≤ horn n i := by
  refine le_trans ?_ (face_le_horn (0 : Fin (n + 1)) i hi.symm)
  rintro ⟨m⟩ _ ⟨x, rfl⟩
  induction m using SimplexCategory.rec with
  | _ d =>
    rw [stdSimplex.mem_face_iff]
    intro k
    simpa using apply_ne_zero_of_comp_eq_const g β h h0 x k

namespace MarkedSSet

/-- Pullback along a monomorphism of a map that already factors through it has
an invertible first projection. -/
theorem isIso_pullback_fst_of_factor {Y E D : MarkedSSet.{u}} (b : Y ⟶ D) (b' : Y ⟶ E)
    (d : E ⟶ D) [Mono d] (hb : b' ≫ d = b) : IsIso (pullback.fst b d) := by
  subst hb
  let s : IsPullback (𝟙 Y) b' (b' ≫ d) d := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ by simp)
      (fun s ↦ by rw [← cancel_mono d]; simpa using s.condition)
      (fun s m h₁ _ ↦ by simpa using h₁)⟩⟩
  have h : s.isoPullback.hom ≫ pullback.fst (b' ≫ d) d = 𝟙 Y := s.isoPullback_hom_fst
  exact ⟨s.isoPullback.hom, by
    rw [← cancel_mono (pullback.fst (b' ≫ d) d), Category.assoc, h, Category.comp_id,
      Category.id_comp], h⟩

/-- Pullback along a monomorphism `d` sends a map whose test base factors
through `d` to an arrow isomorphic to itself. -/
theorem baseChangeTotal_mem_of_factor {A B E D : MarkedSSet.{u}} (W : MorphismProperty MarkedSSet.{u})
    [W.RespectsIso] (f : A ⟶ B) (hf : W f) (b : B ⟶ D) (b' : B ⟶ E) (d : E ⟶ D) [Mono d]
    (hb : b' ≫ d = b) :
    W ((baseChangeTotal d).map (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b)) := by
  have hA : IsIso (pullback.fst (f ≫ b) d) :=
    isIso_pullback_fst_of_factor _ (f ≫ b') d (by rw [Category.assoc, hb])
  have hB : IsIso (pullback.fst b d) := isIso_pullback_fst_of_factor _ b' d hb
  let k : pullback (f ≫ b) d ⟶ pullback b d :=
    (baseChangeTotal d).map (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b)
  have hk : k ≫ pullback.fst b d = pullback.fst (f ≫ b) d ≫ f := pullback.lift_fst _ _ _
  let e : Arrow.mk k ≅ Arrow.mk f :=
    Arrow.isoMk (asIso (pullback.fst (f ≫ b) d)) (asIso (pullback.fst b d)) hk.symm
  exact (W.arrow_iso_iff e).2 hf

/-- Pullback along `d` sends a monomorphism `f` to an isomorphism when the
first projection of the target pullback factors through `f` and `f` reflects
marked edges. -/
theorem isIso_baseChangeTotal_of_factor {A B E D : MarkedSSet.{u}} (f : A ⟶ B) [Mono f.hom]
    (hrefl : ∀ e : (Δ[1] : SSet.{u}) ⟶ A.obj, e ≫ f.hom ∈ B.marked → e ∈ A.marked)
    (b : B ⟶ D) (d : E ⟶ D) (g : (pullback b d).obj ⟶ A.obj)
    (hg : g ≫ f.hom = (pullback.fst b d).hom) :
    IsIso ((baseChangeTotal d).map (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b)) := by
  let φ : pullback b d ⟶ A := ⟨g, fun {e} he ↦ hrefl _ (by
    rw [Category.assoc, hg]
    exact (pullback.fst b d).map_mem he)⟩
  have hφ : φ ≫ f = pullback.fst b d := hom_ext hg
  have : Mono f := (forget.{u}).mono_of_mono_map (by change Mono f.hom; infer_instance)
  let k : pullback (f ≫ b) d ⟶ pullback b d :=
    (baseChangeTotal d).map (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b)
  have hk₁ : k ≫ pullback.fst b d = pullback.fst (f ≫ b) d ≫ f := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd b d = pullback.snd (f ≫ b) d := pullback.lift_snd _ _ _
  let inv : pullback b d ⟶ pullback (f ≫ b) d :=
    pullback.lift φ (pullback.snd b d) (by rw [reassoc_of% hφ, pullback.condition])
  have e₁ : inv ≫ pullback.fst (f ≫ b) d = φ := pullback.lift_fst _ _ _
  have e₂ : inv ≫ pullback.snd (f ≫ b) d = pullback.snd b d := pullback.lift_snd _ _ _
  have : IsIso k := by
    refine ⟨inv, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [← cancel_mono f, Category.assoc, Category.assoc, reassoc_of% e₁, hφ, hk₁,
          Category.id_comp]
      · rw [Category.assoc, e₂, hk₂, Category.id_comp]
    · apply pullback.hom_ext
      · rw [Category.assoc, hk₁, reassoc_of% e₁, hφ, Category.id_comp]
      · rw [Category.assoc, hk₂, e₂, Category.id_comp]
  exact this

end MarkedSSet

/-- A map from a simplex to `Δ¹` sending the initial vertex to `1` is constant at `1`. -/
theorem eq_const_one_of_yonedaEquiv_zero {n : ℕ} (β : (Δ[n] : SSet.{u}) ⟶ Δ[1])
    (h : SSet.yonedaEquiv β 0 = 1) :
    β = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  change SSet.yonedaEquiv β j = (1 : Fin 2)
  exact ((stdSimplex.monotone_apply _ (Fin.zero_le j)).trans' h.ge).antisymm' (Fin.le_last _)

/-- The minimal marking of a monomorphism reflects marked edges. -/
theorem flat_marked_of_comp_mono {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (e : (Δ[1] : SSet.{u}) ⟶ A) (he : e ≫ i ∈ (MarkedSSet.flat.obj B).marked) :
    e ∈ (MarkedSSet.flat.obj A).marked := by
  obtain ⟨x, hx⟩ := he
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hv : i.app _ (e.app _ v) = x := by
    have h := ConcreteCategory.congr_hom (congr_app hx (op ⦋0⦌)) v
    simpa using h.symm
  refine ⟨e.app _ v, ?_⟩
  rw [← cancel_mono i, SSet.const_comp, hv, hx]

namespace MarkedSSet

section ColorFiber

variable {E D : SSet.{u}} {ι : E ⟶ D} {c : D ⟶ Δ[1]}
  (hι : IsPullback ι (stdSimplex.isTerminalObj₀.from E) c (stdSimplex.δ 0))
include hι

private theorem mono_sharp_map_of_isPullback_final : Mono (sharp.map ι) := by
  have : Mono ι := hι.mono_fst_of_mono
  exact (forget.{u}).mono_of_mono_map (by change Mono ι; infer_instance)

private theorem leftFibrations_of_isPullback_final : leftFibrations ι :=
  leftFibrations.of_isPullback hι.flip leftFibrations_finalEndpoint

private theorem pullback_fst_comp_color {Y : MarkedSSet.{u}} (b : Y ⟶ sharp.obj D) :
    (pullback.fst b (sharp.map ι)).hom ≫ b.hom ≫ c =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  have h : (pullback.fst b (sharp.map ι)).hom ≫ b.hom =
      (pullback.snd b (sharp.map ι)).hom ≫ ι :=
    (comp_hom _ _).symm.trans ((congrArg Hom.hom (pullback.condition (f := b)
      (g := sharp.map ι))).trans (comp_hom _ _))
  rw [reassoc_of% h, hι.w, stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]

private theorem factor_of_yonedaEquiv_zero {n : ℕ} {Y : MarkedSSet.{u}} (hY : Y.obj = Δ[n])
    (b : Y ⟶ sharp.obj D) (h : SSet.yonedaEquiv (eqToHom hY.symm ≫ b.hom ≫ c) 0 = 1) :
    ∃ b' : Y ⟶ sharp.obj E, b' ≫ sharp.map ι = b := by
  have hc : b.hom ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    have := eq_const_one_of_yonedaEquiv_zero _ h
    rw [← cancel_epi (eqToHom hY.symm), this, SSet.comp_const]
  have hw : b.hom ≫ c = stdSimplex.isTerminalObj₀.from Y.obj ≫ stdSimplex.δ 0 := by
    rw [hc, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  exact ⟨(sharpHomEquiv _ _).symm (hι.lift b.hom _ hw), hom_ext (hι.lift_fst _ _ _)⟩

/-- Pullback along the inclusion of the final fiber carries marked anodyne maps
over `D♯` to marked anodyne maps. -/
theorem overTest_markedAnodyne_of_isPullback_final {A B : MarkedSSet.{u}} {f : A ⟶ B}
    (hf : markedAnodyne f) :
    overTest (sharp.obj D) (baseChangeTotal (sharp.map ι)) markedAnodyne f := by
  have : Mono (sharp.map ι) := mono_sharp_map_of_isPullback_final hι
  have hleft := leftFibrations_of_isPullback_final hι
  have : IsWeaklySaturated.{u}
      (overTest (sharp.obj D) (baseChangeTotal (sharp.map ι)) markedAnodyne.{u}) :=
    isWeaklySaturated_overTest _ _
  refine weakSaturation_le (G := markedAnodyneGenerators)
    (W := overTest (sharp.obj D) (baseChangeTotal (sharp.map ι)) markedAnodyne) ?_ f hf
  intro X Y j hj
  rcases hj with ((hinner | hlast) | hcomp) | hkan
  · cases hinner with
    | mk n i h₀ hn =>
      intro b
      by_cases ht : SSet.yonedaEquiv (b.hom ≫ c) 0 = 0
      · have : Mono (flat.map Λ[n, i].ι).hom := by change Mono Λ[n, i].ι; infer_instance
        have hr := range_le_horn_of_comp_eq_const (pullback.fst b (sharp.map ι)).hom (b.hom ≫ c)
          (pullback_fst_comp_color hι b) ht i (ne_of_gt h₀)
        have : IsIso ((baseChangeTotal (sharp.map ι)).map
            (Over.homMk (flat.map Λ[n, i].ι) : Over.mk (flat.map Λ[n, i].ι ≫ b) ⟶ Over.mk b)) :=
          isIso_baseChangeTotal_of_factor _ (fun e he ↦ flat_marked_of_comp_mono _ e he) b _
            (Subcomplex.lift _ hr) (Subcomplex.lift_ι _ _)
        exact markedAnodyne.of_isIso _
      · have h1 : SSet.yonedaEquiv (eqToHom rfl ≫ b.hom ≫ c) 0 = 1 := by
          rw [eqToHom_refl, Category.id_comp]
          revert ht
          generalize SSet.yonedaEquiv (b.hom ≫ c) 0 = x
          intro ht
          fin_cases x <;> simp_all
        obtain ⟨b', hb'⟩ := factor_of_yonedaEquiv_zero hι (n := n) (Y := flat.obj Δ[n]) rfl b h1
        exact baseChangeTotal_mem_of_factor markedAnodyne _ (markedAnodyne_flat_map_horn_ι h₀ hn)
          b b' _ hb'
  · cases hlast with
    | mk n =>
      intro b
      by_cases ht : SSet.yonedaEquiv (b.hom ≫ c) 0 = 0
      · have : Mono (lastHornInclusion.{u} n).hom := by
          change Mono Λ[n + 1, Fin.last (n + 1)].ι; infer_instance
        have hr := range_le_horn_of_comp_eq_const (pullback.fst b (sharp.map ι)).hom (b.hom ≫ c)
          (pullback_fst_comp_color hι b) ht (Fin.last (n + 1)) (Fin.last_pos.ne')
        have : IsIso ((baseChangeTotal (sharp.map ι)).map
            (Over.homMk (lastHornInclusion n) : Over.mk (lastHornInclusion n ≫ b) ⟶ Over.mk b)) :=
          isIso_baseChangeTotal_of_factor _ (fun _ he ↦ he) b _
            (Subcomplex.lift _ hr) (Subcomplex.lift_ι _ _)
        exact markedAnodyne.of_isIso _
      · have h1 : SSet.yonedaEquiv (eqToHom rfl ≫ b.hom ≫ c) 0 = 1 := by
          rw [eqToHom_refl, Category.id_comp]
          revert ht
          generalize SSet.yonedaEquiv (b.hom ≫ c) 0 = x
          intro ht
          fin_cases x <;> simp_all
        obtain ⟨b', hb'⟩ := factor_of_yonedaEquiv_zero hι (n := n + 1)
          (Y := stdSimplexFinalEdgeMarked n) rfl b h1
        exact baseChangeTotal_mem_of_factor markedAnodyne _ (markedAnodyne_lastHornInclusion n)
          b b' _ hb'
  · cases hcomp
    intro b
    let t := IsPullback.of_hasPullback b (sharp.map ι)
    exact markedAnodyne_pullback_compositionGenerator
      (isPullback_baseChangeTotal (sharp.map ι) (markSubcomplexToSharp Λ[2, 1]) b)
      (leftFibrations.of_isPullback (t.map forget).flip hleft)
      (fun e ↦ (mem_marked_iff_of_isPullback t e).2 ⟨trivial, trivial⟩)
  · cases hkan with
    | mk K =>
      intro b
      exact markedAnodyne_pullback_kanGenerator ι hleft b
        (isPullback_baseChangeTotal (sharp.map ι) (flatToSharp.app K) b)
        (IsPullback.of_hasPullback b (sharp.map ι))

end ColorFiber

/-- Pullback along the base inclusion `K♯ ⟶ (K◁)♯` of a left cone carries marked
anodyne maps over `(K◁)♯` to marked anodyne maps. -/
theorem markedAnodyne_baseChangeTotal_leftConeBase (K : SSet.{u}) {A B : MarkedSSet.{u}}
    {f : A ⟶ B} (hf : markedAnodyne f) (b : B ⟶ sharp.obj (simplicialLeftCone K)) :
    markedAnodyne ((baseChangeTotal (sharp.map (simplicialLeftConeDiagram.app K))).map
      (Over.homMk f : Over.mk (f ≫ b) ⟶ Over.mk b)) :=
  overTest_markedAnodyne_of_isPullback_final
    (isPullback_simplicialJoinInr_color (Δ[0] : SSet.{u}) K) hf b

end MarkedSSet

end

end HigherToposTheory
