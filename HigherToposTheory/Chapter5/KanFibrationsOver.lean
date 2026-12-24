module

public import HigherToposTheory.Chapter5.PathsOver
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Kan fibrations equivalent to a given map

Let `B` be a Kan complex. A map `H ⟶ B` can be replaced by a Kan fibration `E ⟶ B` along a homotopy
equivalence `H ⟶ E`. Two such replacements are homotopy equivalent over `B`, in a way compatible
with the maps from `H` up to homotopy (`exists_equivalence_over_of_replacements`). At each point of
`H` this homotopy is an edge over a constant path of `B`. So the fibre of `E ⟶ B` is a model of the
homotopy fibre of `H ⟶ B` which does not depend on the choice of `E`.

On the fibres over a point the equivalence is the comparison of fibres (`IsFibreComparison`), which
is unique up to homotopy (`IsFibreComparison.unique`).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem trivialKanFibrations_of_equivalence {X S : SSet.{u}} [X.KanComplex] [S.KanComplex]
    {f : X ⟶ S} [Fibration f] (h : categoricalEquivalences f) : trivialKanFibrations f := by
  have hf : IsLeftFibration f := by
    intro n i hi
    exact (SSet.modelCategoryQuillen.fibration_iff f).1 inferInstance _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  have hcf : SSet.categoricalFibrations f :=
    (SSet.categoricalFibrations_iff_quasicategoryIsofibrations f).2
      (quasicategoryIsofibrations_of_isLeftFibration hf)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨hcf, h⟩

private theorem categoricalEquivalences_of_anodyne {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {i : X ⟶ Y} (hi : anodyneExtensions i) : categoricalEquivalences i :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan i).2
    (homotopyInverse_of_anodyne_comparison (i := 𝟙 X) (anodyneExtensions.id_mem X) hi i
      (Category.id_comp i))

/-- A map of Kan complexes is an equivalence followed by a Kan fibration. -/
theorem exists_replacement_by_kanFibration {H B : SSet.{u}} [H.KanComplex] [B.KanComplex]
    (f : H ⟶ B) : ∃ (E : SSet.{u}) (k : H ⟶ E) (p : E ⟶ B),
      Fibration p ∧ categoricalEquivalences k ∧ k ≫ p = f := by
  let F := factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp
    SSet.modelCategoryQuillen.J.rlp f
  have : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  have : F.Z.KanComplex := isFibrant_of_fibration F.p
  exact ⟨F.Z, F.i, F.p, inferInstance, categoricalEquivalences_of_anodyne F.hi, F.fac⟩

theorem map_comp_congr {K L M : SSet.{u}} {x y : K ⟶ L}
    (h : toKanHomotopyCategory.map x = toKanHomotopyCategory.map y) (z : L ⟶ M) :
    toKanHomotopyCategory.map (x ≫ z) = toKanHomotopyCategory.map (y ≫ z) := by
  rw [Functor.map_comp, h, Functor.map_comp]

/-- The map of fibres over `w` given by a map `x : E ⟶ G` over `B`. -/
@[expose] noncomputable def fibreMap {E G B : SSet.{u}} {p : E ⟶ B} {q : G ⟶ B}
    (x : E ⟶ G) (h : x ≫ q = p)
    (w : (Δ[0] : SSet.{u}) ⟶ B) : pullback p w ⟶ pullback q w :=
  pullback.lift (pullback.fst p w ≫ x) (pullback.snd p w)
    (by rw [Category.assoc, h, pullback.condition])

@[reassoc]
theorem fibreMap_fst {E G B : SSet.{u}} {p : E ⟶ B} {q : G ⟶ B} (x : E ⟶ G) (h : x ≫ q = p)
    (w : (Δ[0] : SSet.{u}) ⟶ B) :
    fibreMap x h w ≫ pullback.fst q w = pullback.fst p w ≫ x :=
  pullback.lift_fst _ _ _

theorem fibreMap_comp {E G K B : SSet.{u}} {p : E ⟶ B} {q : G ⟶ B} {r : K ⟶ B} (x : E ⟶ G)
    (h : x ≫ q = p) (y : G ⟶ K) (h' : y ≫ r = q) (w : (Δ[0] : SSet.{u}) ⟶ B) :
    fibreMap (p := p) (q := r) (x ≫ y) (by rw [Category.assoc, h', h]) w =
      fibreMap x h w ≫ fibreMap y h' w := by
  apply pullback.hom_ext <;> simp [fibreMap]

/-- **The comparison of fibres.** Let `p : E ⟶ B` and `q : G ⟶ B` be Kan fibrations, with maps
`k : H ⟶ E` and `l : H ⟶ G` over `B`. A map `D` from the fibre of `p` over `w` to the fibre of `q`
is *the comparison of fibres* for `k` and `l` if there is an equivalence `j : H ⟶ Z` and a Kan
fibration `F` from `Z` to `E ×_B G` which factors `(k, l)`, such that `D` composed with the map of
fibres of `Z ⟶ E` is homotopic to the map of fibres of `Z ⟶ G`. If `k` is an equivalence, then this
determines `D` up to homotopy (`IsFibreComparison.unique`). -/
@[expose] def IsFibreComparison {H E G B : SSet.{u}} (k : H ⟶ E) (p : E ⟶ B) (l : H ⟶ G) (q : G ⟶ B)
    (w : (Δ[0] : SSet.{u}) ⟶ B) (D : pullback p w ⟶ pullback q w) : Prop :=
  ∃ (Z : SSet.{u}) (j : H ⟶ Z) (F : Z ⟶ pullback p q), Fibration F ∧ categoricalEquivalences j ∧
    j ≫ F ≫ pullback.fst p q = k ∧ j ≫ F ≫ pullback.snd p q = l ∧
    toKanHomotopyCategory.map (fibreMap (p := F ≫ pullback.fst p q ≫ p) (F ≫ pullback.fst p q)
        (Category.assoc _ _ _) w ≫ D) =
      toKanHomotopyCategory.map (fibreMap (F ≫ pullback.snd p q)
        ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) pullback.condition.symm)) w)

private theorem comp_comp_of_isIso {C : Type*} [Category* C] {X Y W : C} (f : X ⟶ Y) [IsIso f]
    (g : Y ⟶ X) (h : g ≫ f = 𝟙 _) (m : X ⟶ W) : f ≫ g ≫ m = m := by
  rw [← Category.assoc, show f ≫ g = 𝟙 _ from by rw [← cancel_mono f, Category.assoc, h,
    Category.comp_id, Category.id_comp], Category.id_comp]

private theorem isIso_map_fibreMap {E G B : SSet.{u}} [B.KanComplex] {p : E ⟶ B} {q : G ⟶ B}
    [Fibration p] [Fibration q] {x : E ⟶ G} (hx : categoricalEquivalences x) (h : x ≫ q = p)
    (w : (Δ[0] : SSet.{u}) ⟶ B) : IsIso (toKanHomotopyCategory.map (fibreMap x h w)) := by
  have : (Δ[0] : SSet.{u}).KanComplex := by
    apply (kanComplex_iff_hornFilling _).2
    intro n i f
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := kanFibration_pullback_snd p w
  have := kanFibration_pullback_snd q w
  have : (pullback p w).KanComplex := isFibrant_of_fibration (pullback.snd p w)
  have : (pullback q w).KanComplex := isFibrant_of_fibration (pullback.snd q w)
  have : E.KanComplex := isFibrant_of_fibration p
  have : G.KanComplex := isFibrant_of_fibration q
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations x h w
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hx))

/-- **Uniqueness of the comparison of fibres.** If `k` is an equivalence, two comparisons of fibres
for `k` and `l` are homotopic. -/
theorem IsFibreComparison.unique {H E G B : SSet.{u}} [H.KanComplex] [B.KanComplex] {k : H ⟶ E}
    {p : E ⟶ B} {l : H ⟶ G} {q : G ⟶ B} [Fibration p] [Fibration q]
    (hk : categoricalEquivalences k) {w : (Δ[0] : SSet.{u}) ⟶ B}
    {D D' : pullback p w ⟶ pullback q w}
    (h : IsFibreComparison k p l q w D) (h' : IsFibreComparison k p l q w D') :
    toKanHomotopyCategory.map D = toKanHomotopyCategory.map D' := by
  obtain ⟨Z₁, j₁, F₁, hF₁, hj₁, hk₁, hl₁, e₁⟩ := h
  obtain ⟨Z₂, j₂, F₂, hF₂, hj₂, hk₂, hl₂, e₂⟩ := h'
  have hj : j₁ ≫ F₁ = j₂ ≫ F₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hk₁, Category.assoc, hk₂]
    · rw [Category.assoc, hl₁, Category.assoc, hl₂]
  let W := factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.rlp
    (pullback.lift j₁ j₂ hj)
  have : Fibration W.p := (SSet.modelCategoryQuillen.fibration_iff _).2 W.hp
  have := kanFibration_pullback_fst F₁ F₂
  have := kanFibration_pullback_fst p q
  have : E.KanComplex := isFibrant_of_fibration p
  have : (pullback p q).KanComplex := isFibrant_of_fibration (pullback.fst p q)
  have : Z₁.KanComplex := isFibrant_of_fibration F₁
  have : (pullback F₁ F₂).KanComplex := isFibrant_of_fibration (pullback.fst F₁ F₂)
  have : W.Z.KanComplex := isFibrant_of_fibration W.p
  have hi : categoricalEquivalences W.i := categoricalEquivalences_of_anodyne W.hi
  let F := (W.p ≫ pullback.fst F₁ F₂) ≫ F₁
  have hF : F = (W.p ≫ pullback.snd F₁ F₂) ≫ F₂ := by
    simp only [F, Category.assoc, pullback.condition]
  have hx : categoricalEquivalences (F ≫ pullback.fst p q) := by
    refine categoricalEquivalences.of_precomp _ _ hi ?_
    have : W.i ≫ F ≫ pullback.fst p q = k := by
      simp only [F, Category.assoc]
      rw [← Category.assoc W.i, W.fac, pullback.lift_fst_assoc, hk₁]
    rwa [this]
  have : IsIso (toKanHomotopyCategory.map (fibreMap (p := F ≫ pullback.fst p q ≫ p)
      (F ≫ pullback.fst p q) (Category.assoc _ _ _) w)) := isIso_map_fibreMap hx _ w
  have key {Z : SSet.{u}} {G' : Z ⟶ pullback p q} {D : pullback p w ⟶ pullback q w}
      (e : toKanHomotopyCategory.map (fibreMap (p := G' ≫ pullback.fst p q ≫ p)
          (G' ≫ pullback.fst p q) (Category.assoc _ _ _) w ≫ D) =
        toKanHomotopyCategory.map (fibreMap (G' ≫ pullback.snd p q)
          ((Category.assoc _ _ _).trans (congrArg (G' ≫ ·) pullback.condition.symm)) w))
      (a : W.Z ⟶ Z) (ha : F = a ≫ G') :
      toKanHomotopyCategory.map (fibreMap (p := F ≫ pullback.fst p q ≫ p)
          (F ≫ pullback.fst p q) (Category.assoc _ _ _) w ≫ D) =
        toKanHomotopyCategory.map (fibreMap (F ≫ pullback.snd p q)
          ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) pullback.condition.symm)) w) := by
    have ha' : a ≫ G' ≫ pullback.fst p q ≫ p = F ≫ pullback.fst p q ≫ p := by
      rw [ha, Category.assoc]
    have h₁ : fibreMap (p := F ≫ pullback.fst p q ≫ p) (F ≫ pullback.fst p q)
        (Category.assoc _ _ _) w = fibreMap a ha' w ≫ fibreMap (G' ≫ pullback.fst p q)
          (Category.assoc _ _ _) w := by
      apply pullback.hom_ext <;> simp [fibreMap, ha]
    have h₂ : fibreMap (F ≫ pullback.snd p q)
        ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) pullback.condition.symm)) w =
          fibreMap a ha' w ≫ fibreMap (G' ≫ pullback.snd p q)
            ((Category.assoc _ _ _).trans (congrArg (G' ≫ ·) pullback.condition.symm)) w := by
      apply pullback.hom_ext <;> simp [fibreMap, ha]
    refine (congrArg (fun m ↦ toKanHomotopyCategory.map (m ≫ D)) h₁).trans ?_
    refine Eq.trans ?_ (congrArg toKanHomotopyCategory.map h₂).symm
    exact (congrArg toKanHomotopyCategory.map (Category.assoc _ _ _)).trans
      ((Functor.map_comp _ _ _).trans ((congrArg (toKanHomotopyCategory.map (fibreMap a ha' w) ≫ ·)
        e).trans (Functor.map_comp _ _ _).symm))
  have h₃ := (key e₁ _ rfl).trans (key e₂ _ hF).symm
  rw [Functor.map_comp, Functor.map_comp] at h₃
  exact (cancel_epi _).1 h₃

/-- **Uniqueness of the replacement by a Kan fibration.** Let `k : H ⟶ E` and `l : H ⟶ G` be
homotopy equivalences of Kan complexes over a Kan complex `B`, where `E` and `G` are Kan fibrations
over `B`. There is a homotopy equivalence `d : E ⟶ G` over `B` such that `k ≫ d` is homotopic to
`l`. At each point of `H` the two maps are joined by an edge over a constant path. -/
theorem exists_equivalence_over_of_replacements {H E G B : SSet.{u}} [H.KanComplex] [B.KanComplex]
    {p : E ⟶ B} {q : G ⟶ B} [Fibration p] [Fibration q] {k : H ⟶ E} {l : H ⟶ G}
    (hk : categoricalEquivalences k) (hl : categoricalEquivalences l) (h : k ≫ p = l ≫ q) :
    ∃ d : E ⟶ G, categoricalEquivalences d ∧ d ≫ q = p ∧
      toKanHomotopyCategory.map (k ≫ d) = toKanHomotopyCategory.map l ∧
      (∀ v : (Δ[0] : SSet.{u}) ⟶ H, PathOver q (constPath (v ≫ k ≫ p)) (v ≫ k ≫ d) (v ≫ l)) ∧
      ∀ (w : (Δ[0] : SSet.{u}) ⟶ B) (D : pullback p w ⟶ pullback q w),
        D ≫ pullback.fst q w = pullback.fst p w ≫ d → IsFibreComparison k p l q w D := by
  have : E.KanComplex := isFibrant_of_fibration p
  have : G.KanComplex := isFibrant_of_fibration q
  have := kanFibration_pullback_fst p q
  have := kanFibration_pullback_snd p q
  have : (pullback p q).KanComplex := isFibrant_of_fibration (pullback.fst p q)
  let F := factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp SSet.modelCategoryQuillen.J.rlp
    (pullback.lift k l h)
  have : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  have : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hi : categoricalEquivalences F.i := categoricalEquivalences_of_anodyne F.hi
  have h₁ : F.i ≫ F.p ≫ pullback.fst p q = k := by
    rw [← Category.assoc, F.fac, pullback.lift_fst]
  have h₂ : F.i ≫ F.p ≫ pullback.snd p q = l := by
    rw [← Category.assoc, F.fac, pullback.lift_snd]
  have e₁ : categoricalEquivalences (F.p ≫ pullback.fst p q) :=
    categoricalEquivalences.of_precomp _ _ hi (by rwa [h₁])
  have e₂ : categoricalEquivalences (F.p ≫ pullback.snd p q) :=
    categoricalEquivalences.of_precomp _ _ hi (by rwa [h₂])
  have ht := trivialKanFibrations_of_equivalence e₁
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ht
  have hs' : categoricalEquivalences s :=
    categoricalEquivalences.of_postcomp _ _ e₁ (by rw [hs]; exact categoricalEquivalences.id_mem _)
  refine ⟨s ≫ F.p ≫ pullback.snd p q, categoricalEquivalences.comp_mem _ _ hs' e₂, ?_, ?_,
    fun v ↦ ?_, fun w D hD ↦ ⟨F.Z, F.i, F.p, inferInstance, hi, h₁, h₂, ?_⟩⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition]
    simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ p) hs
  · have : IsIso (toKanHomotopyCategory.map (F.p ≫ pullback.fst p q)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 e₁)
    have h₃ : toKanHomotopyCategory.map (k ≫ s) = toKanHomotopyCategory.map F.i := by
      rw [← cancel_mono (toKanHomotopyCategory.map (F.p ≫ pullback.fst p q)), ← Functor.map_comp,
        ← Functor.map_comp, h₁, Category.assoc, hs, Category.comp_id]
    rw [← Category.assoc, Functor.map_comp, h₃, ← Functor.map_comp, h₂]
  · have h₄ : PathOver (F.p ≫ pullback.fst p q) (constPath (v ≫ k)) (v ≫ k ≫ s) (v ≫ F.i) :=
      pathOver_of_trivialKanFibrations ht
        (by rw [δ_one_constPath, Category.assoc, Category.assoc, hs, Category.comp_id])
        (by rw [δ_zero_constPath, Category.assoc, h₁])
    have h₅ := h₄.map (r' := q) (g := F.p ≫ pullback.snd p q) (m := p)
      (by rw [Category.assoc, Category.assoc, pullback.condition])
    simp only [Category.assoc, h₂] at h₅ ⊢
    exact h₅
  · have hs₁ : s ≫ F.p ≫ pullback.fst p q ≫ p = p := by
      simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ p) hs
    have : Fibration (F.p ≫ pullback.fst p q ≫ p) := by
      rw [← Category.assoc]
      infer_instance
    have h₃ : D = fibreMap s hs₁ w ≫ fibreMap (F.p ≫ pullback.snd p q)
        ((Category.assoc _ _ _).trans (congrArg (F.p ≫ ·) pullback.condition.symm)) w := by
      apply pullback.hom_ext
      · rw [hD, Category.assoc, fibreMap_fst, fibreMap_fst_assoc]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h₄ : fibreMap s hs₁ w ≫ fibreMap (p := F.p ≫ pullback.fst p q ≫ p)
        (F.p ≫ pullback.fst p q) (Category.assoc _ _ _) w = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, fibreMap_fst, fibreMap_fst_assoc, hs, Category.comp_id,
          Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have := isIso_map_fibreMap (p := F.p ≫ pullback.fst p q ≫ p) (q := p) e₁
      (Category.assoc _ _ _) w
    have h₅ := congrArg toKanHomotopyCategory.map h₄
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h₅
    refine (Functor.map_comp _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((congrArg toKanHomotopyCategory.map h₃).trans
      (Functor.map_comp _ _ _))).trans ?_
    exact comp_comp_of_isIso _ _ h₅ _

/-- Homotopy equivalent Kan fibrations over `B` have homotopy equivalent pullbacks. -/
theorem categoricalEquivalences_pullbackMap_of_kanFibrations {E G B T : SSet.{u}} [B.KanComplex]
    [T.KanComplex] {p : E ⟶ B} {q : G ⟶ B} [Fibration p] [Fibration q] {d : E ⟶ G}
    (hd : categoricalEquivalences d) (h : d ≫ q = p) (t : T ⟶ B) :
    categoricalEquivalences (pullback.lift (f := q) (g := t) (pullback.fst p t ≫ d)
      (pullback.snd p t) (by rw [Category.assoc, h, pullback.condition])) := by
  have : E.KanComplex := isFibrant_of_fibration p
  have : G.KanComplex := isFibrant_of_fibration q
  have := kanFibration_pullback_snd p t
  have := kanFibration_pullback_snd q t
  have : (pullback p t).KanComplex := isFibrant_of_fibration (pullback.snd p t)
  have : (pullback q t).KanComplex := isFibrant_of_fibration (pullback.snd q t)
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations d h t
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hd))

end HigherToposTheory
