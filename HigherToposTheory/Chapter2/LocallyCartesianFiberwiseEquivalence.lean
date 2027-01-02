module

public import HigherToposTheory.Chapter2.LocallyCartesianConsequences
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison

import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CategoricalIntervals
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

/-!
# Equivalences on the fibers of locally Cartesian fibrations

[HTT Corollary 2.4.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=150),
April 2017, printed p. 132.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

private theorem essSurj_of_categoricalEquivalence_vertexFibers {C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) [InnerFibration q] [InnerFibration (p ≫ q)]
    (h : ∀ s : E _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (kanPullbackMapOver (q := q) p rfl (SSet.const s : (Δ[0] : SSet.{u}) ⟶ E))) :
    (mapHomotopyCategory p).EssSurj := by
  constructor
  intro y
  let z := HomotopyCategory.objEquiv y
  let v : (Δ[0] : SSet.{u}) ⟶ E := SSet.const (q.app (op ⦋0⦌) z)
  let f := kanPullbackMapOver (q := q) p rfl v
  let t := strictFiberVertex q z rfl
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback (p ≫ q) v).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : (pullback q v).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have hEss := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1
    (h (q.app (op ⦋0⦌) z)).categoricalEquivalences |>.1
  obtain ⟨x, ⟨e⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk t)
  let j := mapHomotopyCategory (pullback.fst q v)
  refine ⟨(mapHomotopyCategory (pullback.fst (p ≫ q) v)).obj x, ⟨?_⟩⟩
  have w : f ≫ pullback.fst q v = pullback.fst (p ≫ q) v ≫ p := pullback.lift_fst _ _ _
  have w' : (mapHomotopyCategory p).obj ((mapHomotopyCategory (pullback.fst (p ≫ q) v)).obj x) =
      j.obj ((mapHomotopyCategory f).obj x) := by
    have hComp : mapHomotopyCategory (pullback.fst (p ≫ q) v) ⋙ mapHomotopyCategory p =
        mapHomotopyCategory f ⋙ j := by
      change (hoFunctor.map (pullback.fst (p ≫ q) v) ≫ hoFunctor.map p).toFunctor =
        (hoFunctor.map f ≫ hoFunctor.map (pullback.fst q v)).toFunctor
      rw [← Functor.map_comp, ← Functor.map_comp, w]
    exact congrArg (fun F ↦ F.obj x) hComp
  have ht : j.obj (HomotopyCategory.mk t) = y := by
    change HomotopyCategory.mk ((pullback.fst q v).app (op ⦋0⦌) t) = y
    rw [strictFiberVertex_fst]
    exact HomotopyCategory.objEquiv.symm_apply_apply y
  exact eqToIso w' ≪≫ j.mapIso e ≪≫ eqToIso ht

private theorem hasSimplicialHomotopyInverse_of_kan_vertexFibers {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {p : X ⟶ Z} {q : Y ⟶ Z}
    [Fibration p] [Fibration q] (f : X ⟶ Y) (w : f ≫ q = p)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ Z,
      HasSimplicialHomotopyInverse (kanPullbackMapOver f w v)) :
    HasSimplicialHomotopyInverse f := by
  let i : Over.mk p ⟶ Over.mk q := Over.homMk f w
  have hpKan : fibrations SSet.{u} p := by rwa [← HomotopicalAlgebra.fibration_iff]
  have hqKan : fibrations SSet.{u} q := by rwa [← HomotopicalAlgebra.fibration_iff]
  have hp : leftFibrations p := (kanFibrations_eq_left_inf_right.le _ hpKan).1
  have hq : leftFibrations q := (kanFibrations_eq_left_inf_right.le _ hqKan).1
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hIso (v : (Δ[0] : SSet.{u}) ⟶ Z) :
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left) := by
    let : Fibration (pullback.snd p v) := kanFibration_pullback_snd p v
    let : Fibration (pullback.snd q v) := kanFibration_pullback_snd q v
    let : (pullback p v).KanComplex := isFibrant_of_fibration (pullback.snd p v)
    let : (pullback q v).KanComplex := isFibrant_of_fibration (pullback.snd q v)
    change IsIso (toKanHomotopyCategory.map (kanPullbackMapOver f w v))
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (h v)
  let v := 𝟙 Z
  let g := ((Over.pullback v).map i).left
  have hG := kanIso_pullback_of_leftFibrations_of_vertexFibers i hp hq hIso v
  let F := toKanHomotopyCategory
  have hg : g ≫ pullback.fst q v = pullback.fst p v ≫ f := pullback.lift_fst _ _ _
  have : IsIso (F.map (pullback.fst p v)) := inferInstance
  have : IsIso (F.map (pullback.fst q v)) := inferInstance
  have : IsIso (F.map (pullback.fst p v) ≫ F.map f) := by
    rw [← Functor.map_comp, ← hg, Functor.map_comp]
    exact IsIso.comp_isIso
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    (IsIso.of_isIso_comp_left (F.map (pullback.fst p v)) (F.map f))

private theorem strictConePostcomp_comp {K C D E : SSet.{u}} (d : K ⟶ C)
    (z : (Δ[0] : SSet.{u}) ⟶ C) (p : C ⟶ D) (q : D ⟶ E) {d' : K ⟶ D} {d'' : K ⟶ E}
    (hd' : 𝟙 K ≫ d ≫ p = d') (hd'' : 𝟙 K ≫ d' ≫ q = d'')
    (h : 𝟙 K ≫ d ≫ (p ≫ q) = d'') :
    simplicialOvercategoryFiberChange d (𝟙 K) p hd' z ≫
        simplicialOvercategoryFiberChange d' (𝟙 K) q hd'' (z ≫ p) ≫
        (simplicialOvercategoryFiberCongr rfl (Category.assoc z p q)).hom =
      simplicialOvercategoryFiberChange d (𝟙 K) (p ≫ q) h z := by
  apply simplicialOvercategoryFiber_hom_ext
  let m := simplicialOvercategoryFiberChange d (𝟙 K) p hd' z
  let n := simplicialOvercategoryFiberChange d' (𝟙 K) q hd'' (z ≫ p)
  let a := (simplicialOvercategoryFiberCongr (r := d'') rfl (Category.assoc z p q)).hom
  have w : m ≫ n ≫ a = (m ≫ n) ≫ a := (Category.assoc m n a).symm
  rw [w, simplicialOvercategoryFiberHomEquiv_congr_hom, simplicialOvercategoryFiberHomEquiv_change_id]
  have hl := simplicialOvercategoryFiberHomEquiv_change_id d p hd' z (𝟙 _)
  have hr := simplicialOvercategoryFiberHomEquiv_change_id d (p ≫ q) h z (𝟙 _)
  rw [Category.id_comp] at hl hr
  rw [hl, hr, Category.assoc]

private theorem strictConePostcomp_restrict {K L C D : SSet.{u}} (i : K ⟶ L) (d : L ⟶ C)
    (z : (Δ[0] : SSet.{u}) ⟶ C) (p : C ⟶ D) {d' : L ⟶ D}
    (hd' : 𝟙 L ≫ d ≫ p = d') :
    restrictionFiberSquareTop i d z ≫
        simplicialOvercategoryFiberChange (i ≫ d) (𝟙 K) p
          (show 𝟙 K ≫ (i ≫ d) ≫ p = i ≫ d' by rw [Category.id_comp, Category.assoc, ← hd',
            Category.id_comp]) z =
      simplicialOvercategoryFiberChange d (𝟙 L) p hd' z ≫
        restrictionFiberSquareTop i d' (z ≫ p) := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_change_id, simplicialOvercategoryFiberHomEquiv_restrict,
    simplicialOvercategoryFiberHomEquiv_restrict_self]
  have hp := simplicialOvercategoryFiberHomEquiv_change_id d p hd' z (𝟙 _)
  rw [Category.id_comp] at hp
  rw [hp, Category.assoc]

open CartesianMonoidalCategory in
/-- Postcomposition on the source-repeating degenerate base vertex. -/
private theorem edgeDegenerateVertex_postcomp {D E : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ D)
    (z : (Δ[0] : SSet.{u}) ⟶ D) (he : stdSimplex.δ (1 : Fin 2) ≫ e = z)
    (q : D ⟶ E) :
    edgeDegenerateVertex e z he ≫ restrictionFiberSquareLeft q e z =
      edgeDegenerateVertex (e ≫ q) (z ≫ q) (by rw [← Category.assoc, he]) := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_change_id,
    simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex,
    simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex, Category.assoc]

open LeanFormalizations.Quasicategories in
private theorem categoricalEquivalence_of_rightMappingFiberComparisons {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (p : C ⟶ D) (q : D ⟶ E) [InnerFibration q] [InnerFibration (p ≫ q)]
    (h : ∀ s : E _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (kanPullbackMapOver (q := q) p rfl (SSet.const s : (Δ[0] : SSet.{u}) ⟶ E)))
    (hMapping : ∀ (x y : C _⦋0⦌)
      (v : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
        ((p ≫ q).app (op ⦋0⦌) x) ((p ≫ q).app (op ⦋0⦌) y)),
      HasSimplicialHomotopyInverse (kanPullbackMapOver
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p q x y).symm v)) :
    SimplicialMap.IsCategoricalEquivalence p := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
  refine (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse p).2
    ⟨essSurj_of_categoricalEquivalence_vertexFibers p q h, fun x y ↦ ?_⟩
  let : Fibration (LeanFormalizations.Quasicategories.rightMappingSpaceMap (p ≫ q) x y) :=
    LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap (p ≫ q) x y
  let : Fibration (LeanFormalizations.Quasicategories.rightMappingSpaceMap q
      (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) :=
    LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap q _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (p.app (op ⦋0⦌) x)
      (p.app (op ⦋0⦌) y)).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x))
      (q.app (op ⦋0⦌) (p.app (op ⦋0⦌) y))).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_of_kan_vertexFibers
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y)
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p q x y).symm (hMapping x y)

private noncomputable def cartesianFiberSequencePostcomp {C D E : SSet.{u}} (p : C ⟶ D) (q : D ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = x ≫ (p ≫ q)) :
    cartesianFiberSequenceSpace (p ≫ q) e x hx ⟶
      cartesianFiberSequenceSpace q (e ≫ p) (x ≫ p) (by simpa only [Category.assoc] using hx) := by
  let L := restrictionFiberSquareLeft (p ≫ q) e x
  let s := edgeDegenerateVertex (e ≫ p ≫ q) (x ≫ p ≫ q) hx
  let F := pullback.fst L s
  let T := pullback.snd L s
  let i := restrictionFiberSquareLeft p e x
  let γ := (simplicialOvercategoryFiberCongr (Category.assoc e p q).symm
    (Category.assoc x p q).symm).hom
  have hPost : i ≫ restrictionFiberSquareLeft q (e ≫ p) (x ≫ p) = L ≫ γ := by
    apply simplicialOvercategoryFiber_hom_ext
    conv_lhs => rw [simplicialOvercategoryFiberHomEquiv_change_id]
    conv_rhs => rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
    have h₁ := simplicialOvercategoryFiberHomEquiv_change_id e p (Category.id_comp _) x (𝟙 _)
    have h₂ := simplicialOvercategoryFiberHomEquiv_change_id e (p ≫ q) (Category.id_comp _) x (𝟙 _)
    rw [Category.id_comp] at h₁ h₂
    rw [h₁, h₂, Category.assoc]
  have hPoint : s ≫ γ = edgeDegenerateVertex ((e ≫ p) ≫ q) ((x ≫ p) ≫ q)
      (by simpa only [Category.assoc] using hx) := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom]
    dsimp only [s]
    rw [simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex,
      simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex, Category.assoc]
  have hPullback : F ≫ L = T ≫ s := pullback.condition
  exact pullback.lift (F ≫ i) T (calc
    _ = F ≫ L ≫ γ := by simp only [Category.assoc, hPost]
    _ = T ≫ s ≫ γ := by simpa only [Category.assoc] using congrArg (· ≫ γ) hPullback
    _ = _ := congrArg (T ≫ ·) hPoint)

private theorem cartesianFiberSequencePostcomp_fst {C D E : SSet.{u}} (p : C ⟶ D) (q : D ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = x ≫ (p ≫ q)) :
    cartesianFiberSequencePostcomp p q e x hx ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ restrictionFiberSquareLeft p e x := pullback.lift_fst _ _ _

private theorem cartesianFiberSequencePostcomp_restrict_fst {K C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = x ≫ (p ≫ q)) (k : K ⟶ Δ[1]) :
    cartesianFiberSequencePostcomp p q e x hx ≫
        cartesianFiberSequenceRestriction q (e ≫ p) (x ≫ p)
          (by simpa only [Category.assoc] using hx) k ≫ pullback.fst _ _ =
      cartesianFiberSequenceRestriction (p ≫ q) e x hx k ≫ pullback.fst _ _ ≫
        simplicialOvercategoryFiberChange (k ≫ e) (𝟙 _) p
          (r := k ≫ e ≫ p) (by simp only [Category.id_comp, Category.assoc]) x := by
  rw [cartesianFiberSequenceRestriction_fst, cartesianFiberSequenceRestriction_fst_assoc,
    ← Category.assoc (cartesianFiberSequencePostcomp p q e x hx), cartesianFiberSequencePostcomp_fst]
  simp only [Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·)
    (strictConePostcomp_restrict k e x p (Category.id_comp (e ≫ p))).symm

private noncomputable def cartesianFiberSequencePointIso {C E : SSet.{u}} (q : C ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) {x x' : (Δ[0] : SSet.{u}) ⟶ C} (h : x = x')
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x ≫ q)
    (hx' : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x' ≫ q) :
    cartesianFiberSequenceSpace q e x hx ≅ cartesianFiberSequenceSpace q e x' hx' :=
  eqToIso (by subst x'; rfl)

@[reassoc]
private theorem cartesianFiberSequencePointIso_restrict_fst {K C E : SSet.{u}} (q : C ⟶ E)
    (e : (Δ[1] : SSet.{u}) ⟶ C) {x x' : (Δ[0] : SSet.{u}) ⟶ C} (h : x = x')
    (hx : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x ≫ q)
    (hx' : stdSimplex.δ (1 : Fin 2) ≫ e ≫ q = x' ≫ q) (k : K ⟶ Δ[1]) :
    (cartesianFiberSequencePointIso q e h hx hx').hom ≫
        cartesianFiberSequenceRestriction q e x' hx' k ≫ pullback.fst _ _ =
      cartesianFiberSequenceRestriction q e x hx k ≫ pullback.fst _ _ ≫
        (simplicialOvercategoryFiberCongr rfl h).hom := by
  subst x'
  simp [cartesianFiberSequencePointIso, simplicialOvercategoryFiberCongr]

private theorem cartesianFiberSequenceFst_via_restriction {C E : SSet.{u}}
    (q : C ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
    (hx : (e ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = q.app (op ⦋0⦌) x)
    (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y) :
    cartesianFiberSequenceFst q e hx hy ≫ pullback.fst _ _ =
      cartesianFiberSequenceRestriction q e (SSet.const x) (cartesianFiberSequence_source_eq hx)
          (stdSimplex.δ (0 : Fin 2)) ≫ pullback.fst _ _ ≫
        (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq hy) rfl).hom := by
  rw [cartesianFiberSequenceFst_fst, cartesianFiberSequenceRestriction_fst_assoc]
  apply congrArg (pullback.fst _ _ ≫ ·)
  symm
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_congr_hom, simplicialOvercategoryFiberHomEquiv_restrict_self,
    simplicialOvercategoryFiberHomEquiv_restrict_self]

private theorem cartesianFiberSequencePostcomp_target {C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
    (hx : (e ≫ (p ≫ q)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (p ≫ q).app (op ⦋0⦌) x)
    (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)
    (hx' : ((e ≫ p) ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x))
    (hy' : (e ≫ p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = p.app (op ⦋0⦌) y) :
    cartesianFiberSequencePostcomp p q e (SSet.const x) (cartesianFiberSequence_source_eq hx) ≫
        (cartesianFiberSequencePointIso q (e ≫ p) (SSet.const_comp x p) _
          (cartesianFiberSequence_source_eq hx')).hom ≫
        cartesianFiberSequenceFst q (e ≫ p) hx' hy' ≫ pullback.fst _ _ =
      cartesianFiberSequenceFst (p ≫ q) e hx hy ≫ pullback.fst _ _ ≫ rightMappingSpaceMap p x y := by
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  have h := cartesianFiberSequencePostcomp_restrict_fst p q e (SSet.const x)
    (cartesianFiberSequence_source_eq hx) k
  rw [cartesianFiberSequenceFst_via_restriction, reassoc_of% (cartesianFiberSequenceFst_via_restriction (p ≫ q) e hx hy)]
  rw [cartesianFiberSequencePointIso_restrict_fst_assoc]
  simp only [← Category.assoc] at h ⊢
  rw [h]
  simp only [Category.assoc]
  have composeCongr {K X : SSet.{u}} {r r' : K ⟶ X} {z z' : (Δ[0] : SSet.{u}) ⟶ X}
      (hr : r = r') (hz : z = z') :
      (simplicialOvercategoryFiberCongr (r := r) rfl hz).hom ≫
        (simplicialOvercategoryFiberCongr hr (z := z') rfl).hom =
      (simplicialOvercategoryFiberCongr hr hz).hom := by
    subst r' z'
    simp [simplicialOvercategoryFiberCongr]
  rw [composeCongr]
  rw [simplicialOvercategoryFiberChange_congr_rightMappingSpaceMap p _
    (cartesianFiberSequence_target_eq hy) (cartesianFiberSequence_target_eq hy')]

private theorem mono_rightMappingSpaceMap_of_mono {C D : SSet.{u}} (p : C ⟶ D) [Mono p]
    (x y : C _⦋0⦌) : Mono (rightMappingSpaceMap p x y) := by
  constructor
  intro T f g h
  apply (rightMappingSpaceHomEquiv T x y).injective
  apply Subtype.ext
  apply (cancel_mono p).1
  have h' := congrArg (fun u ↦ (rightMappingSpaceHomEquiv T _ _ u).val) h
  simpa only [rightMappingSpaceMap_homEquiv] using h'

private theorem rightMappingSpaceMapOfEq_comp_coneInclusion {A B C D : SSet.{u}}
    (m : A ⟶ B) (a : A ⟶ C) (b : B ⟶ D) (p : C ⟶ D) (w : m ≫ b = a ≫ p)
    {u v : A _⦋0⦌} {u' v' : B _⦋0⦌} (hu : m.app (op ⦋0⦌) u = u')
    (hv : m.app (op ⦋0⦌) v = v')
    {z d : (Δ[0] : SSet.{u}) ⟶ C} {d' : (Δ[0] : SSet.{u}) ⟶ D}
    (ha : SSet.const (a.app (op ⦋0⦌) u) = z) (ha' : SSet.const (a.app (op ⦋0⦌) v) = d)
    (hb : SSet.const (b.app (op ⦋0⦌) u') = z ≫ p) (hb' : SSet.const (b.app (op ⦋0⦌) v') = d')
    (hd' : 𝟙 _ ≫ d ≫ p = d') :
    rightMappingSpaceMapOfEq m hu hv ≫ rightMappingSpaceMap b u' v' ≫
        (simplicialOvercategoryFiberCongr hb' hb).hom =
      rightMappingSpaceMap a u v ≫ (simplicialOvercategoryFiberCongr ha' ha).hom ≫
        simplicialOvercategoryFiberChange d (𝟙 _) p hd' z := by
  apply simplicialOvercategoryFiber_hom_ext
  let T := rightMappingSpace u v
  let M := rightMappingSpaceMapOfEq m hu hv
  let A' := rightMappingSpaceMap a u v
  let B' := rightMappingSpaceMap b u' v'
  let γA := (simplicialOvercategoryFiberCongr ha' ha).hom
  let γB := (simplicialOvercategoryFiberCongr hb' hb).hom
  let P := simplicialOvercategoryFiberChange d (𝟙 _) p hd' z
  have hM := rightMappingSpaceMapOfEq_homEquiv m hu hv (𝟙 T)
  rw [Category.id_comp] at hM
  have hA := rightMappingSpaceMap_homEquiv a u v (𝟙 T)
  rw [Category.id_comp] at hA
  change (simplicialOvercategoryFiberHomEquiv d' (z ≫ p) T (M ≫ B' ≫ γB)).val =
    (simplicialOvercategoryFiberHomEquiv d' (z ≫ p) T (A' ≫ γA ≫ P)).val
  rw [← Category.assoc M, ← Category.assoc A', simplicialOvercategoryFiberHomEquiv_congr_hom,
    simplicialOvercategoryFiberHomEquiv_change_id, simplicialOvercategoryFiberHomEquiv_congr_hom,
    ← rightMappingSpaceHomEquiv_val, ← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv,
    hM, hA, Category.assoc, Category.assoc, w]

private theorem cartesianFiberSequencePostcomp_source {A B C D E : SSet.{u}}
    (p : C ⟶ D) (q : D ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ C) {x : C _⦋0⦌}
    (hx : (e ≫ (p ≫ q)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (p ≫ q).app (op ⦋0⦌) x)
    (hx' : ((e ≫ p) ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x))
    {a : A ⟶ C} {b : B ⟶ D} {m : A ⟶ B} (hm : m ≫ b = a ≫ p) [Mono b]
    {s : (Δ[0] : SSet.{u}) ⟶ E}
    (ha : IsPullback a (toPoint A) (p ≫ q) s) (hb : IsPullback b (toPoint B) q s)
    (hs : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = s)
    (u v : A _⦋0⦌) (u' v' : B _⦋0⦌) (hu : m.app (op ⦋0⦌) u = u')
    (hv : m.app (op ⦋0⦌) v = v')
    (hau : SSet.const (a.app (op ⦋0⦌) u) = SSet.const x)
    (hav : SSet.const (a.app (op ⦋0⦌) v) = stdSimplex.δ (1 : Fin 2) ≫ e)
    (hbu : SSet.const (b.app (op ⦋0⦌) u') = SSet.const (p.app (op ⦋0⦌) x))
    (hbv : SSet.const (b.app (op ⦋0⦌) v') = stdSimplex.δ (1 : Fin 2) ≫ e ≫ p) :
    cartesianFiberSequencePostcomp p q e (SSet.const x) (cartesianFiberSequence_source_eq hx) ≫
        (cartesianFiberSequencePointIso q (e ≫ p) (SSet.const_comp x p) _
          (cartesianFiberSequence_source_eq hx')).hom ≫
        cartesianFiberSequenceSndOf q (e ≫ p) hx' hb
          (by simpa only [Category.assoc] using hs) u' v' hbu hbv =
      cartesianFiberSequenceSndOf (p ≫ q) e hx ha hs u v hau hav ≫ rightMappingSpaceMapOfEq m hu hv := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let c := cartesianFiberSequencePostcomp p q e (SSet.const x) (cartesianFiberSequence_source_eq hx)
  have hEdge : stdSimplex.δ (1 : Fin 2) ≫ (e ≫ p) ≫ q = (SSet.const x ≫ p) ≫ q := by
    simpa only [Category.assoc] using cartesianFiberSequence_source_eq hx
  let d := (cartesianFiberSequencePointIso q (e ≫ p) (SSet.const_comp x p) hEdge
    (cartesianFiberSequence_source_eq hx')).hom
  let j := rightMappingSpaceMap b u' v' ≫ (simplicialOvercategoryFiberCongr hbv hbu).hom
  let : Mono (rightMappingSpaceMap b u' v') := mono_rightMappingSpaceMap_of_mono b u' v'
  let : Mono j := inferInstanceAs (Mono (_ ≫ _))
  apply (cancel_mono j).1
  have hB := cartesianFiberSequenceSndOf_comp q (e ≫ p) hx' hb
    (by simpa only [Category.assoc] using hs) u' v' hbu hbv
  have hA := cartesianFiberSequenceSndOf_comp (p ≫ q) e hx ha hs u v hau hav
  have hNaturality := rightMappingSpaceMapOfEq_comp_coneInclusion m a b p hm hu hv hau hav
    (hbu.trans (SSet.const_comp x p).symm) hbv
    (by simp only [Category.id_comp, Category.assoc])
  have hPost := cartesianFiberSequencePostcomp_restrict_fst p q e (SSet.const x)
    (cartesianFiberSequence_source_eq hx) k
  have hPoint := cartesianFiberSequencePointIso_restrict_fst q (e ≫ p) (SSet.const_comp x p)
    hEdge (cartesianFiberSequence_source_eq hx') k
  change (c ≫ d ≫ cartesianFiberSequenceSndOf q (e ≫ p) hx' hb _ u' v' hbu hbv) ≫ j = _
  dsimp only [j]
  simp only [Category.assoc]
  rw [hB]
  rw [← cartesianFiberSequenceRestriction_fst q (e ≫ p) (SSet.const (p.app (op ⦋0⦌) x))
    (cartesianFiberSequence_source_eq hx') k]
  dsimp only [d, c]
  rw [hPoint, reassoc_of% hPost]
  have hCongr {K X : SSet.{u}} {r r' : K ⟶ X} {z z' z'' : (Δ[0] : SSet.{u}) ⟶ X}
      (hr : r = r') (hz : z = z') (hz' : z' = z'') :
      (simplicialOvercategoryFiberCongr hr hz).hom ≫
        (simplicialOvercategoryFiberCongr (r := r') rfl hz').hom =
      (simplicialOvercategoryFiberCongr hr (hz.trans hz')).hom := by
    subst r' z' z''
    simp [simplicialOvercategoryFiberCongr]
  have hNat := congrArg (· ≫ (simplicialOvercategoryFiberCongr (r := k ≫ e ≫ p) rfl
    (SSet.const_comp x p)).hom) hNaturality
  simp only [Category.assoc] at hNat
  rw [hCongr] at hNat
  rw [cartesianFiberSequenceRestriction_fst_assoc, ← reassoc_of% hA]
  simpa only [Category.assoc] using congrArg (cartesianFiberSequenceSndOf (p ≫ q) e hx ha hs u v hau hav ≫ ·)
    hNat.symm

private theorem hasSimplicialHomotopyInverse_of_span_comparison
    {F F' A A' B B' : SSet.{u}} [A.KanComplex] [A'.KanComplex]
    [B.KanComplex] [B'.KanComplex]
    {a : F ⟶ A} {a' : F' ⟶ A'} {b : F ⟶ B} {b' : F' ⟶ B'}
    (ha : trivialKanFibrations a) (ha' : trivialKanFibrations a')
    (hb : trivialKanFibrations b) (hb' : trivialKanFibrations b')
    {f : F ⟶ F'} {g : A ⟶ A'} {h : B ⟶ B'}
    (hA : f ≫ a' = a ≫ g) (hB : f ≫ b' = b ≫ h)
    (hh : HasSimplicialHomotopyInverse h) : HasSimplicialHomotopyInverse g := by
  have hTriv {X Y : SSet.{u}} {k : X ⟶ Y} (hk : trivialKanFibrations k) :
      categoricalEquivalences k := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rwa [SSet.rlp_monomorphisms]
  have hH := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan h).2 hh
  have hf : categoricalEquivalences f := by
    apply categoricalEquivalences.of_postcomp f b' (hTriv hb')
    rw [hB]
    exact categoricalEquivalences.comp_mem _ _ (hTriv hb) hH
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan g).1
  apply categoricalEquivalences.of_precomp a g (hTriv ha)
  rw [← hA]
  exact categoricalEquivalences.comp_mem _ _ hf (hTriv ha')

private theorem isCartesianEdge_pullbackLift {X S : SSet.{u}} (p : X ⟶ S)
    {e : (Δ[1] : SSet.{u}) ⟶ X} {β : (Δ[1] : SSet.{u}) ⟶ S} (hβ : e ≫ p = β)
    (he : IsLocallyCartesianEdge p e) :
    IsCartesianEdge (pullback.snd p β)
      (pullback.lift e (𝟙 (Δ[1] : SSet.{u})) (by rw [hβ, Category.id_comp])) := by
  let η := pullback.lift e (𝟙 (Δ[1] : SSet.{u})) (by rw [hβ, Category.id_comp])
  apply isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id _ η (pullback.lift_snd _ _ _)
  apply (isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p β) η).2
  rwa [show η ≫ pullback.fst p β = e from pullback.lift_fst _ _ _]

private noncomputable def fiberOverEdge {X S : SSet.{u}} (p : X ⟶ S) (β : (Δ[1] : SSet.{u}) ⟶ S)
    (i : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) {z : (Δ[0] : SSet.{u}) ⟶ S} (hz : i ≫ β = z) :
    pullback p z ⟶ pullback p β :=
  pullback.lift (pullback.fst p z) (pullback.snd p z ≫ i)
    (by rw [Category.assoc, hz, pullback.condition])

private theorem isPullback_fiberOverEdge {X S : SSet.{u}} (p : X ⟶ S)
    (β : (Δ[1] : SSet.{u}) ⟶ S) (i : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (z : (Δ[0] : SSet.{u}) ⟶ S) (hz : i ≫ β = z) :
    IsPullback (fiberOverEdge p β i hz) (toPoint _) (pullback.snd p β) i := by
  let a := fiberOverEdge p β i hz
  have ha : a ≫ pullback.fst p β = pullback.fst p z := pullback.lift_fst _ _ _
  have hs : pullback.snd p z = toPoint _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback p β)
  · rw [ha, hz, ← hs]
    exact IsPullback.of_hasPullback p z
  · rw [← hs]
    exact pullback.lift_snd _ _ _

private theorem trivialKanFibrations_cartesianFiberSequence_toRightMappingSpace
    {X : SSet.{u}} (r : X ⟶ (Δ[1] : SSet.{u})) (e : (Δ[1] : SSet.{u}) ⟶ X)
    {x y : X _⦋0⦌} (hx : (e ≫ r).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      r.app (op ⦋0⦌) x) (hy : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y)
    (he : IsCartesianEdge r e) (h : e ≫ r = 𝟙 _) :
    trivialKanFibrations (cartesianFiberSequenceFst r e hx hy ≫ pullback.fst _ _) := by
  have hx₀ : r.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 := by
    rw [← hx, h]
    rfl
  have hy₁ : r.app (op ⦋0⦌) y = stdSimplex.obj₀Equiv.symm 1 := by
    rw [← hy]
    change (e ≫ r).app _ _ = _
    rw [h]
    rfl
  let v := cartesianFiberSequenceBaseVertex r e hx hy
  have hi : IsIso (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) :=
    isIso_const_rightMappingSpace_stdSimplex_one hx₀ hy₁ v
  have : IsIso (pullback.fst (rightMappingSpaceMap r x y) (SSet.const v)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso hi
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_cartesianFiberSequenceFst r e hx hy he)
    (trivialKanFibrations.of_isIso _)

private theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_over_edge
    {A B C D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) (q : D ⟶ (Δ[1] : SSet.{u})) [InnerFibration q] [InnerFibration (p ≫ q)]
    (e : (Δ[1] : SSet.{u}) ⟶ C) (he : e ≫ (p ≫ q) = 𝟙 _)
    (hC : IsCartesianEdge (p ≫ q) e) (hD : IsCartesianEdge q (e ≫ p))
    {a : A ⟶ C} {b : B ⟶ D} (m : A ⟶ B) (hm : m ≫ b = a ≫ p)
    (ha : IsPullback a (toPoint A) (p ≫ q) (stdSimplex.δ (1 : Fin 2)))
    (hb : IsPullback b (toPoint B) q (stdSimplex.δ (1 : Fin 2)))
    (u v : A _⦋0⦌) (hv : SSet.const (a.app (op ⦋0⦌) v) = stdSimplex.δ (1 : Fin 2) ≫ e)
    (hFiber : SimplicialMap.IsCategoricalEquivalence m) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap p (a.app (op ⦋0⦌) u)
      (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
  let x := a.app (op ⦋0⦌) u
  let y := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let u' := m.app (op ⦋0⦌) u
  let v' := m.app (op ⦋0⦌) v
  have hq : (e ≫ p) ≫ q = 𝟙 _ := by rwa [Category.assoc]
  have hs : stdSimplex.δ (1 : Fin 2) ≫ e ≫ (p ≫ q) = stdSimplex.δ (1 : Fin 2) := by
    rw [he, Category.comp_id]
  have hs' : stdSimplex.δ (1 : Fin 2) ≫ (e ≫ p) ≫ q = stdSimplex.δ (1 : Fin 2) := by
    rw [hq, Category.comp_id]
  have hx₀ : (p ≫ q).app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 := by
    change (a ≫ (p ≫ q)).app (op ⦋0⦌) u = _
    rw [ha.w, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rfl
  have hx : (e ≫ (p ≫ q)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (p ≫ q).app (op ⦋0⦌) x := by
    rw [he, hx₀]
    rfl
  have hx' : ((e ≫ p) ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x) := by
    rw [Category.assoc]
    exact hx
  have hbu : SSet.const (b.app (op ⦋0⦌) u') = SSet.const (p.app (op ⦋0⦌) x) :=
    congrArg (fun z ↦ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ D))
      (congrArg (fun k : A ⟶ D ↦ k.app (op ⦋0⦌) u) hm)
  have hbv : SSet.const (b.app (op ⦋0⦌) v') = stdSimplex.δ (1 : Fin 2) ≫ e ≫ p := by
    have h := congrArg (fun k : A ⟶ D ↦ (SSet.const (k.app (op ⦋0⦌) v) : (Δ[0] : SSet.{u}) ⟶ D)) hm
    change SSet.const (b.app (op ⦋0⦌) v') = SSet.const (p.app (op ⦋0⦌) (a.app (op ⦋0⦌) v)) at h
    rw [h, ← SSet.const_comp, hv, Category.assoc]
  let f := cartesianFiberSequencePostcomp p q e (SSet.const x) (cartesianFiberSequence_source_eq hx) ≫
    (cartesianFiberSequencePointIso q (e ≫ p) (SSet.const_comp x p) _
      (cartesianFiberSequence_source_eq hx')).hom
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace u v).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace u' v').KanComplex := rightMappingSpace_kanComplex _ _
  let : Mono b := hb.mono_fst_of_mono (by infer_instance)
  have hMap : HasSimplicialHomotopyInverse (rightMappingSpaceMapOfEq m
      (x := u) (y := v) (x' := u') (y' := v') rfl rfl) := by
    rw [rightMappingSpaceMapOfEq_rfl]
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      m).1 ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
        m).2 ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse m).1
          hFiber.categoricalEquivalences).2) u v
  exact hasSimplicialHomotopyInverse_of_span_comparison
    (trivialKanFibrations_cartesianFiberSequence_toRightMappingSpace (p ≫ q) e hx rfl hC he)
    (trivialKanFibrations_cartesianFiberSequence_toRightMappingSpace q (e ≫ p)
      (y := p.app (op ⦋0⦌) y) hx' rfl hD hq)
    (trivialKanFibrations_cartesianFiberSequenceSndOf (p ≫ q) e hx ha hs u v rfl hv)
    (trivialKanFibrations_cartesianFiberSequenceSndOf q (e ≫ p) hx' hb hs' u' v' hbu hbv)
    (f := f)
    (by simpa only [f, Category.assoc] using cartesianFiberSequencePostcomp_target p q e hx rfl hx' rfl)
    (cartesianFiberSequencePostcomp_source p q e hx hx' hm ha hb hs u v u' v'
      rfl rfl rfl hv hbu hbv) hMap

local notation "sharedRightMappingSpace" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "sharedRightMappingSpaceMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
local notation "sharedRightMappingSpaceHomEquiv" =>
  LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv

private theorem sharedRightMappingSpaceMapTo_comp {A B C D : SSet.{u}}
    {a : A ⟶ C} {b : B ⟶ D} {m : A ⟶ B} {p : C ⟶ D} (hm : m ≫ b = a ≫ p)
    (s t : A _⦋0⦌) {x y : C _⦋0⦌} (hx : a.app (op ⦋0⦌) s = x) (hy : a.app (op ⦋0⦌) t = y)
    (hx' : b.app (op ⦋0⦌) (m.app (op ⦋0⦌) s) = p.app (op ⦋0⦌) x)
    (hy' : b.app (op ⦋0⦌) (m.app (op ⦋0⦌) t) = p.app (op ⦋0⦌) y) :
    sharedRightMappingSpaceMap m s t ≫ rightMappingSpaceMapTo b _ _ hx' hy' =
      rightMappingSpaceMapTo a s t hx hy ≫ sharedRightMappingSpaceMap p x y := by
  apply (sharedRightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [rightMappingSpaceMapTo_homEquiv, LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
    ← Category.id_comp (sharedRightMappingSpaceMap m s t),
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
    ← Category.id_comp (rightMappingSpaceMapTo a s t hx hy), rightMappingSpaceMapTo_homEquiv,
    Category.assoc, hm, Category.assoc]

private theorem isPullback_sharedRightMappingSpaceMapTo_of_edge {P X Y : SSet.{u}}
    {a : P ⟶ X} {b : P ⟶ (Δ[1] : SSet.{u})} {p : X ⟶ Y} {β : (Δ[1] : SSet.{u}) ⟶ Y}
    (h : IsPullback a b p β) (s t : P _⦋0⦌)
    (hs : b.app (op ⦋0⦌) s = stdSimplex.obj₀Equiv.symm 0)
    (ht : b.app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm 1)
    {x y : X _⦋0⦌} (hx : a.app (op ⦋0⦌) s = x) (hy : a.app (op ⦋0⦌) t = y)
    (hβ₀ : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x)
    (hβ₁ : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = p.app (op ⦋0⦌) y) :
    IsPullback (rightMappingSpaceMapTo a s t hx hy) (toPoint _)
      (sharedRightMappingSpaceMap p x y) (SSet.const (rightMappingSpaceEdgePoint β hβ₀ hβ₁)) := by
  subst x y
  have hMap : rightMappingSpaceMapTo a s t rfl rfl = sharedRightMappingSpaceMap a s t := by
    apply (sharedRightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceMapTo a s t rfl rfl), rightMappingSpaceMapTo_homEquiv,
      ← Category.id_comp (sharedRightMappingSpaceMap a s t),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv]
  rw [hMap]
  exact LeanFormalizations.Quasicategories.isPullback_rightMappingSpaceMap_of_edge h s t hs ht

private theorem exists_rightMappingSpaceEdgePoint {Y : SSet.{u}} (x y : Y _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ sharedRightMappingSpace x y) :
    ∃ (β : (Δ[1] : SSet.{u}) ⟶ Y)
      (hx : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x)
      (hy : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y),
      SSet.const (rightMappingSpaceEdgePoint β hx hy) = v := by
  let edge := rightMappingSpaceVertexEquiv x y (SSet.yonedaEquiv v)
  let β := SSet.yonedaEquiv.symm edge.edge
  have hβ : SSet.yonedaEquiv β = edge.edge := Equiv.apply_symm_apply _ _
  have hx : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ β) = x := by
      rw [stdSimplex.yonedaEquiv_δ_comp, hβ]
      exact edge.src_eq
    rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
  have hy : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have h : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ β) = y := by
      rw [stdSimplex.yonedaEquiv_δ_comp, hβ]
      exact edge.tgt_eq
    rwa [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const] at h
  refine ⟨β, hx, hy, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_const]
  apply (rightMappingSpaceVertexEquiv x y).injective
  apply SSet.Edge.ext
  exact (rightMappingSpaceEdgePoint_edge β hx hy).trans hβ

private theorem hasSimplicialHomotopyInverse_sharedRightMappingFiberMap
    {C D E P Q : SSet.{u}} [E.Quasicategory] [P.Quasicategory] [Q.Quasicategory]
    (p : C ⟶ D) (q : D ⟶ E) [InnerFibration q] [InnerFibration (p ≫ q)]
    {a : P ⟶ C} {b : Q ⟶ D} (m : P ⟶ Q) (hm : m ≫ b = a ≫ p)
    (s t : P _⦋0⦌) {x y : C _⦋0⦌} (hx : a.app (op ⦋0⦌) s = x) (hy : a.app (op ⦋0⦌) t = y)
    (hx' : b.app (op ⦋0⦌) (m.app (op ⦋0⦌) s) = p.app (op ⦋0⦌) x)
    (hy' : b.app (op ⦋0⦌) (m.app (op ⦋0⦌) t) = p.app (op ⦋0⦌) y)
    (v : (Δ[0] : SSet.{u}) ⟶ sharedRightMappingSpace ((p ≫ q).app (op ⦋0⦌) x)
      ((p ≫ q).app (op ⦋0⦌) y))
    (hP : IsPullback (rightMappingSpaceMapTo a s t hx hy) (toPoint _)
      (sharedRightMappingSpaceMap (p ≫ q) x y) v)
    (hQ : IsPullback (rightMappingSpaceMapTo b _ _ hx' hy') (toPoint _)
      (sharedRightMappingSpaceMap q (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) v)
    (hMap : HasSimplicialHomotopyInverse (sharedRightMappingSpaceMap m s t)) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver (sharedRightMappingSpaceMap p x y)
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p q x y).symm v) := by
  let f := sharedRightMappingSpaceMap (p ≫ q) x y
  let g := sharedRightMappingSpaceMap q (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  let k := kanPullbackMapOver (sharedRightMappingSpaceMap p x y)
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p q x y).symm v
  let : (sharedRightMappingSpace s t).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (sharedRightMappingSpace (m.app (op ⦋0⦌) s) (m.app (op ⦋0⦌) t)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration f := LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap (p ≫ q) x y
  let : Fibration g := LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap q _ _
  let : Fibration (pullback.snd f v) := kanFibration_pullback_snd f v
  let : Fibration (pullback.snd g v) := kanFibration_pullback_snd g v
  let : (pullback f v).KanComplex := isFibrant_of_fibration (pullback.snd f v)
  let : (pullback g v).KanComplex := isFibrant_of_fibration (pullback.snd g v)
  apply hasSimplicialHomotopyInverse_of_iso_square _ k hP.isoPullback.hom hQ.isoPullback.hom _ hMap
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc]
    rw [show k ≫ pullback.fst g v = pullback.fst f v ≫ sharedRightMappingSpaceMap p x y from
      pullback.lift_fst _ _ _, IsPullback.isoPullback_hom_fst_assoc]
    exact sharedRightMappingSpaceMapTo_comp hm s t hx hy hx' hy'
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem fiberOverEdge_const {X S : SSet.{u}} (p : X ⟶ S)
    (β : (Δ[1] : SSet.{u}) ⟶ S) (i : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    {z : S _⦋0⦌} (hz : i ≫ β = SSet.const z) {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = z)
    (w : (Δ[0] : SSet.{u}) ⟶ pullback p β)
    (hX : w ≫ pullback.fst p β = SSet.const x)
    (hΔ : w ≫ pullback.snd p β = i) :
    SSet.const ((fiberOverEdge p β i hz).app (op ⦋0⦌) (strictFiberVertex p x hx)) = w := by
  let a := fiberOverEdge p β i hz
  let x₀ := strictFiberVertex p x hx
  have haFst : a ≫ pullback.fst p β = pullback.fst p (SSet.const z) := pullback.lift_fst _ _ _
  have haSnd : a ≫ pullback.snd p β = pullback.snd p (SSet.const z) ≫ i := pullback.lift_snd _ _ _
  change SSet.const (a.app (op ⦋0⦌) x₀) = w
  apply pullback.hom_ext
  · rw [SSet.const_comp, hX]
    apply congrArg (fun v ↦ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X))
    change (a ≫ pullback.fst p β).app (op ⦋0⦌) x₀ = x
    rw [haFst, strictFiberVertex_fst]
  · rw [← SSet.const_comp x₀ a, Category.assoc, haSnd, hΔ, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.snd p (SSet.const z)) (𝟙 _), Category.id_comp]

private theorem hasSimplicialHomotopyInverse_sharedRightMappingFiberMap_of_lift
    {C D E : SSet.{u}} [E.Quasicategory] (p : C ⟶ D) (q : D ⟶ E)
    [InnerFibration q] [InnerFibration (p ≫ q)]
    (x y : C _⦋0⦌) (β : (Δ[1] : SSet.{u}) ⟶ E)
    (hβ₀ : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (p ≫ q).app (op ⦋0⦌) x)
    (hβ₁ : β.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (p ≫ q).app (op ⦋0⦌) y)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (heβ : e ≫ (p ≫ q) = β)
    (hey : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const y)
    (he : IsLocallyCartesianEdge (p ≫ q) e) (he' : IsLocallyCartesianEdge q (e ≫ p))
    (hFiber : SimplicialMap.IsCategoricalEquivalence
      (kanPullbackMapOver (q := q) p rfl
        (SSet.const ((p ≫ q).app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ E))) :
    HasSimplicialHomotopyInverse (kanPullbackMapOver (sharedRightMappingSpaceMap p x y)
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp p q x y).symm
      (SSet.const (rightMappingSpaceEdgePoint β hβ₀ hβ₁) : (Δ[0] : SSet.{u}) ⟶ _)) := by
  let r := p ≫ q
  let i := stdSimplex.δ.{u} (1 : Fin 2)
  let z : (Δ[0] : SSet.{u}) ⟶ E := SSet.const (r.app (op ⦋0⦌) x)
  let a₀ := pullback.fst r β
  let b₀ := pullback.fst q β
  let qβ := pullback.snd q β
  let pβ := kanPullbackMapOver (q := q) p rfl β
  let pz := kanPullbackMapOver (q := q) p rfl z
  have hOver : pβ ≫ qβ = pullback.snd r β := pullback.lift_snd _ _ _
  have hz : i ≫ β = z := by
    change stdSimplex.δ (1 : Fin 2) ≫ β = z
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, hβ₀]
  let a := fiberOverEdge r β i hz
  let b := fiberOverEdge q β i hz
  have ha : IsPullback a (toPoint _) (pβ ≫ qβ) i := by
    rw [hOver]
    exact isPullback_fiberOverEdge r β i z hz
  have hb : IsPullback b (toPoint _) qβ i := isPullback_fiberOverEdge q β i z hz
  have hsq : pβ ≫ b₀ = a₀ ≫ p := pullback.lift_fst _ _ _
  have haFst : a ≫ a₀ = pullback.fst r z := pullback.lift_fst _ _ _
  have haSnd : a ≫ pullback.snd r β = pullback.snd r z ≫ i := pullback.lift_snd _ _ _
  have hbFst : b ≫ b₀ = pullback.fst q z := pullback.lift_fst _ _ _
  have hbSnd : b ≫ qβ = pullback.snd q z ≫ i := pullback.lift_snd _ _ _
  have hab : pz ≫ b = a ≫ pβ := by
    apply pullback.hom_ext
    · change (pz ≫ b) ≫ b₀ = (a ≫ pβ) ≫ b₀
      rw [Category.assoc, hbFst, Category.assoc, hsq, ← Category.assoc, haFst]
      exact pullback.lift_fst _ _ _
    · change (pz ≫ b) ≫ qβ = (a ≫ pβ) ≫ qβ
      rw [Category.assoc, hbSnd, Category.assoc, hOver, haSnd, ← Category.assoc,
        show pz ≫ pullback.snd q z = pullback.snd r z from pullback.lift_snd _ _ _]
  let η := pullback.lift e (𝟙 (Δ[1] : SSet.{u})) (by rw [heβ, Category.id_comp])
  have hη₀ : η ≫ pullback.snd r β = 𝟙 _ := pullback.lift_snd _ _ _
  have hη : η ≫ (pβ ≫ qβ) = 𝟙 _ := by rw [hOver]; exact hη₀
  have hηfst : η ≫ a₀ = e := pullback.lift_fst _ _ _
  have hC : IsCartesianEdge (pβ ≫ qβ) η := by
    rw [hOver]
    exact isCartesianEdge_pullbackLift r heβ he
  have heβ' : (e ≫ p) ≫ q = β := by rwa [Category.assoc]
  have hηD : η ≫ pβ =
      pullback.lift (e ≫ p) (𝟙 (Δ[1] : SSet.{u})) (by rw [heβ', Category.id_comp]) := by
    apply pullback.hom_ext
    · simp only [pβ, kanPullbackMapOver, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc, hηfst]
    · change (η ≫ pβ) ≫ qβ = _
      rw [Category.assoc, hOver, hη₀, pullback.lift_snd]
  have hD : IsCartesianEdge qβ (η ≫ pβ) := by
    rw [hηD]
    exact isCartesianEdge_pullbackLift q heβ' he'
  let u := strictFiberVertex r x rfl
  let x' := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hx' : r.app (op ⦋0⦌) x' = r.app (op ⦋0⦌) x := by
    change (e ≫ r).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    rw [heβ]
    exact hβ₀
  let w := strictFiberVertex r x' hx'
  have hw : SSet.const (a.app (op ⦋0⦌) w) = i ≫ η :=
    fiberOverEdge_const r β i hz hx' (i ≫ η)
      (by rw [Category.assoc, hηfst]; exact stdSimplex_δ_one_comp_eq_const e rfl)
      (by rw [Category.assoc, hη₀, Category.comp_id])
  let s := a.app (op ⦋0⦌) u
  let t := η.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have hs : (pullback.snd r β).app (op ⦋0⦌) s = stdSimplex.obj₀Equiv.symm 0 := by
    change (a ≫ pullback.snd r β).app (op ⦋0⦌) u = _
    rw [haSnd]
    change (pullback.snd r z ≫ stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) u = _
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rfl
  have ht : (pullback.snd r β).app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm 1 := by
    change (η ≫ pullback.snd r β).app (op ⦋0⦌) _ = _
    rw [hη₀]
    rfl
  have hsX : a₀.app (op ⦋0⦌) s = x := by
    change (a ≫ a₀).app (op ⦋0⦌) u = _
    rw [haFst, strictFiberVertex_fst]
  have htX : a₀.app (op ⦋0⦌) t = y := by
    change (η ≫ a₀).app (op ⦋0⦌) _ = _
    rw [hηfst]
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      ← stdSimplex_δ_zero_comp_eq_const e rfl, hey]
  have hsD : b₀.app (op ⦋0⦌) (pβ.app (op ⦋0⦌) s) = p.app (op ⦋0⦌) x := by
    change (pβ ≫ b₀).app (op ⦋0⦌) s = _
    rw [hsq]
    change p.app (op ⦋0⦌) (a₀.app (op ⦋0⦌) s) = _
    rw [hsX]
  have htD : b₀.app (op ⦋0⦌) (pβ.app (op ⦋0⦌) t) = p.app (op ⦋0⦌) y := by
    change (pβ ≫ b₀).app (op ⦋0⦌) t = _
    rw [hsq]
    change p.app (op ⦋0⦌) (a₀.app (op ⦋0⦌) t) = _
    rw [htX]
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback r β).Quasicategory := quasicategory_of_innerFibration (pullback.snd r β)
  let : (pullback q β).Quasicategory := quasicategory_of_innerFibration qβ
  let : (pullback r z).Quasicategory := quasicategory_of_innerFibration (pullback.snd r z)
  let : (pullback q z).Quasicategory := quasicategory_of_innerFibration (pullback.snd q z)
  let : InnerFibration (pβ ≫ qβ) := by rw [hOver]; infer_instance
  have hMap := hasSimplicialHomotopyInverse_rightMappingSpaceMap_over_edge
    pβ qβ η hη hC hD pz hab ha hb u w hw hFiber
  let : (rightMappingSpace s t).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (pβ.app (op ⦋0⦌) s) (pβ.app (op ⦋0⦌) t)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (sharedRightMappingSpace s t).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (sharedRightMappingSpace (pβ.app (op ⦋0⦌) s) (pβ.app (op ⦋0⦌) t)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact hasSimplicialHomotopyInverse_sharedRightMappingFiberMap p q pβ hsq s t hsX htX hsD htD _
    (isPullback_sharedRightMappingSpaceMapTo_of_edge (IsPullback.of_hasPullback r β) s t hs ht
      hsX htX hβ₀ hβ₁)
    (isPullback_sharedRightMappingSpaceMapTo_of_edge (IsPullback.of_hasPullback q β) _ _
      (by change (pβ ≫ qβ).app _ s = _; rw [hOver]; exact hs)
      (by change (pβ ≫ qβ).app _ t = _; rw [hOver]; exact ht) hsD htD hβ₀ hβ₁)
    (hasSimplicialHomotopyInverse_of_iso_square _ _ _ _ (rightMappingSpaceIso_naturality pβ s t) hMap)

/-- HTT Corollary 2.4.4.4. A map over a common base that preserves locally Cartesian edges
and is a categorical equivalence on each strict vertex fiber is a categorical equivalence,
provided both structure maps are locally Cartesian fibrations. -/
theorem categoricalEquivalence_of_locallyCartesianFibration_vertexFibers
    {C D E : SSet.{u}} [E.Quasicategory] (p : C ⟶ D) (q : D ⟶ E)
    (hC : IsLocallyCartesianFibration (p ≫ q)) (hD : IsLocallyCartesianFibration q)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ C,
      IsLocallyCartesianEdge (p ≫ q) e → IsLocallyCartesianEdge q (e ≫ p))
    (hFiber : ∀ z : E _⦋0⦌, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := p) (q := q) (p := p ≫ q) rfl
        (SSet.const z : (Δ[0] : SSet.{u}) ⟶ E))) :
    SimplicialMap.IsCategoricalEquivalence p := by
  let : InnerFibration (p ≫ q) := hC.innerFibration
  let : InnerFibration q := hD.innerFibration
  let : C.Quasicategory := quasicategory_of_innerFibration (p ≫ q)
  let : D.Quasicategory := quasicategory_of_innerFibration q
  have hVertex (z : E _⦋0⦌) : SimplicialMap.IsCategoricalEquivalence
      (kanPullbackMapOver (q := q) p rfl (SSet.const z : (Δ[0] : SSet.{u}) ⟶ E)) := by
    let point : (Δ[0] : SSet.{u}) ⟶ E := SSet.const z
    have h : kanPullbackMapOver p rfl point = baseChangeMap (p := p ≫ q) rfl point := by
      apply pullback.hom_ext
      · rw [baseChangeMap_fst]
        exact pullback.lift_fst _ _ _
      · rw [baseChangeMap_snd]
        exact pullback.lift_snd _ _ _
    rw [h]
    exact hFiber z
  apply categoricalEquivalence_of_rightMappingFiberComparisons p q hVertex
  intro x y v
  obtain ⟨β, hβ₀, hβ₁, rfl⟩ := exists_rightMappingSpaceEdgePoint _ _ v
  obtain ⟨e, hey, heβ, he⟩ := (isLocallyCartesianFibration_iff (p ≫ q)).1 hC β (SSet.const y) (by
    rw [stdSimplex_δ_zero_comp_eq_const β hβ₁, SSet.const_comp])
  exact hasSimplicialHomotopyInverse_sharedRightMappingFiberMap_of_lift p q x y β hβ₀ hβ₁
    e heβ hey he (hPreserves e he) (hVertex _)

end HigherToposTheory
