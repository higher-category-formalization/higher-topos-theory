module

public import HigherToposTheory.Chapter3.MarkedStraighteningExtension
import all HigherToposTheory.Chapter3.MarkedStraighteningExtension
public import HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter3.CartesianMappingSimplexApproximation
import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
import HigherToposTheory.Chapter3.MarkedPrisms
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite
import all HigherToposTheory.Chapter3.MarkedUnstraighteningDetection
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningSourceChange

/-!
# Marked straightening of Cartesian mapping simplices

HTT Lemma 3.2.3.3 (April 9, 2017, printed pp. 189–191,
[PDF pp. 207–209](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=207)).

For every contravariant diagram `D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}` and every
vertex `i : Fin (n + 1)` of `Δ[n]`, the vertex-fiber comparison map
`ψ_i^{M^♮(D)} : T((M^♮(D))_i) ⟶ St⁺_{Δ[n]}(M^♮(D))(i)` is an absolute
Cartesian equivalence of marked simplicial sets.
-/

universe u

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.EnrichedCategory
  Opposite SSet MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [-instance] MarkedSSet.sharpSliceEnrichment

private theorem restrict_component_eqToHom_local {C D : SmallSimplicialCategory.{u}}
    (r : C ⟶ D) {F G : MarkedSimplicialPresheafDiagram D} (a : F ⟶ G) (x : C) :
    MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.restrict r).map a) x ≫
      eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r G x) =
    eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r F x) ≫
      MarkedSimplicialPresheafDiagram.component a (r.obj x) := by
  apply MarkedSSet.hom_ext
  change (MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.restrict r).map a) x).hom ≫
      MarkedSSet.forget.map (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r G x)) =
    MarkedSSet.forget.map (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r F x)) ≫
      (MarkedSimplicialPresheafDiagram.component a (r.obj x)).hom
  rw [eqToHom_map, eqToHom_map, eqToHom_refl, eqToHom_refl]
  change (MarkedSimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.restrict r).map a) x).hom ≫ 𝟙 _ =
    𝟙 _ ≫ (MarkedSimplicialPresheafDiagram.component a (r.obj x)).hom
  rw [Category.comp_id, Category.id_comp, MarkedSimplicialPresheafDiagram.component_hom,
    MarkedSimplicialPresheafDiagram.component_hom]
  exact SimplicialPresheafDiagram.restrict_component r a.hom x

private theorem extendAdjunction_homEquiv_hom {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) {F : MarkedSimplicialPresheafDiagram B} {G : MarkedSimplicialPresheafDiagram D}
    (a : (MarkedSimplicialPresheafDiagram.extend i).obj F ⟶ G) :
    ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F G a).hom =
      (SimplicialPresheafDiagram.extendAdjunction i).homEquiv F.diagram G.diagram a.hom := by
  simp only [MarkedSimplicialPresheafDiagram.extendAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private theorem markedDiagram_comp_hom {B : SmallSimplicialCategory.{u}}
    {F G H : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

private theorem homMap_comp_assoc {A B C : SmallSimplicialCategory.{u}}
    {F : A ⟶ B} {G : B ⟶ C} {a b : A} {c d : B} {s t : C}
    (ha : F.obj a = c) (hb : F.obj b = d) (hc : G.obj c = s) (hd : G.obj d = t) :
    LeanFormalizations.Quasicategories.RightMappingComparison.homMap F ha hb ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap G hc hd =
    LeanFormalizations.Quasicategories.RightMappingComparison.homMap (F ≫ G)
      ((congrArg G.obj ha).trans hc) ((congrArg G.obj hb).trans hd) :=
  LeanFormalizations.Quasicategories.RightMappingComparison.homMap_comp rfl ha hb hc hd _ _

private theorem homMap_eq {A B : SmallSimplicialCategory.{u}} {F G : A ⟶ B} (h : F = G)
    {a b : A} {s t : B} (ha : F.obj a = s) (hb : F.obj b = t)
    (ha' : G.obj a = s) (hb' : G.obj b = t) :
    LeanFormalizations.Quasicategories.RightMappingComparison.homMap F ha hb =
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap G ha' hb' := by
  subst h
  rfl

private theorem homMap_comp9 {A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 : SmallSimplicialCategory.{u}}
    {f0 : A0 ⟶ A1} {f1 : A1 ⟶ A2} {f2 : A2 ⟶ A3} {f3 : A3 ⟶ A4} {f4 : A4 ⟶ A5}
    {f5 : A5 ⟶ A6} {f6 : A6 ⟶ A7} {f7 : A7 ⟶ A8} {f8 : A8 ⟶ A9} {g : A0 ⟶ A9}
    (heq : f0 ≫ f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 ≫ f7 ≫ f8 = g)
    {a0 b0 : A0} {a1 b1 : A1} {a2 b2 : A2} {a3 b3 : A3} {a4 b4 : A4}
    {a5 b5 : A5} {a6 b6 : A6} {a7 b7 : A7} {a8 b8 : A8} {a9 b9 : A9}
    {ha0 : f0.obj a0 = a1} {hb0 : f0.obj b0 = b1}
    {ha1 : f1.obj a1 = a2} {hb1 : f1.obj b1 = b2}
    {ha2 : f2.obj a2 = a3} {hb2 : f2.obj b2 = b3}
    {ha3 : f3.obj a3 = a4} {hb3 : f3.obj b3 = b4}
    {ha4 : f4.obj a4 = a5} {hb4 : f4.obj b4 = b5}
    {ha5 : f5.obj a5 = a6} {hb5 : f5.obj b5 = b6}
    {ha6 : f6.obj a6 = a7} {hb6 : f6.obj b6 = b7}
    {ha7 : f7.obj a7 = a8} {hb7 : f7.obj b7 = b8}
    {ha8 : f8.obj a8 = a9} {hb8 : f8.obj b8 = b9}
    {hag : g.obj a0 = a9} {hbg : g.obj b0 = b9} :
    (((((((LeanFormalizations.Quasicategories.RightMappingComparison.homMap f0 ha0 hb0 ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f1 ha1 hb1) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f2 ha2 hb2) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f3 ha3 hb3) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f4 ha4 hb4) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f5 ha5 hb5) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f6 ha6 hb6) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f7 ha7 hb7) ≫
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap f8 ha8 hb8 =
      LeanFormalizations.Quasicategories.RightMappingComparison.homMap g hag hbg := by
  subst heq
  rw [homMap_comp_assoc, homMap_comp_assoc, homMap_comp_assoc, homMap_comp_assoc,
    homMap_comp_assoc, homMap_comp_assoc, homMap_comp_assoc, homMap_comp_assoc]
  exact homMap_eq (by simp only [Category.assoc]) _ _ _ _

private theorem comp_restrictCompIso_component_hom {B C D : SmallSimplicialCategory.{u}}
    (i : B ⟶ C) (j : C ⟶ D) {F : MarkedSimplicialPresheafDiagram B}
    {G : MarkedSimplicialPresheafDiagram D}
    (a : F ⟶ (MarkedSimplicialPresheafDiagram.restrict (i ≫ j)).obj G) (b : B) :
    SimplicialPresheafDiagram.component (a ≫ (restrictCompIso i j G).hom).hom b =
      SimplicialPresheafDiagram.component a.hom b := by
  rw [markedDiagram_comp_hom, SimplicialPresheafDiagram.component_comp]
  have h : SimplicialPresheafDiagram.component (restrictCompIso i j G).hom.hom b = 𝟙 _ := by
    dsimp only [restrictCompIso, restrictCompHom]
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ b
  rw [h]
  exact Category.comp_id _

private theorem extendAdjunction_homEquiv_naturality_left {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) {F F' : MarkedSimplicialPresheafDiagram B} {G : MarkedSimplicialPresheafDiagram D}
    (t : F ⟶ F') (a : (MarkedSimplicialPresheafDiagram.extend i).obj F' ⟶ G) :
    ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F G)
        ((MarkedSimplicialPresheafDiagram.extend i).map t ≫ a) =
      t ≫ ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F' G) a := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  rw [extendAdjunction_homEquiv_hom, markedDiagram_comp_hom, markedDiagram_comp_hom,
    extendAdjunction_homEquiv_hom]
  exact (SimplicialPresheafDiagram.extendAdjunction i).homEquiv_naturality_left t.hom a.hom

private theorem extendAdjunction_homEquiv_naturality_right {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) {F : MarkedSimplicialPresheafDiagram B} {G G' : MarkedSimplicialPresheafDiagram D}
    (a : (MarkedSimplicialPresheafDiagram.extend i).obj F ⟶ G) (b : G ⟶ G') :
    ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F G') (a ≫ b) =
      ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F G) a ≫
        (MarkedSimplicialPresheafDiagram.restrict i).map b := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  rw [extendAdjunction_homEquiv_hom, markedDiagram_comp_hom, markedDiagram_comp_hom,
    extendAdjunction_homEquiv_hom]
  exact (SimplicialPresheafDiagram.extendAdjunction i).homEquiv_naturality_right a.hom b.hom

private theorem extendAdjunction_unit_hom {B D : SmallSimplicialCategory.{u}}
    (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram B) :
    ((MarkedSimplicialPresheafDiagram.extendAdjunction i).unit.app F).hom =
      (SimplicialPresheafDiagram.extendAdjunction i).unit.app F.diagram := by
  have h : (MarkedSimplicialPresheafDiagram.extendAdjunction i).unit.app F =
      ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv F _) (𝟙 _) :=
    (Adjunction.homEquiv_id _ _).symm
  rw [h, extendAdjunction_homEquiv_hom]
  exact Adjunction.homEquiv_id _ _

private theorem yonedaEquiv_const_one {X : SSet.{u}} (v : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) = X.σ (0 : Fin 1) v := by
  have h : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rfl

private theorem mono_vertexMap {n : ℕ} (i : Fin (n + 1)) :
    Mono (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) :=
  ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem lastDiagramMap_cast {m : ℕ} (D : (Fin (m + 2))ᵒᵖ ⥤ SSet.{u})
    (d : SimplexCategoryᵒᵖ) {i : Fin (m + 2)} (hi : i = Fin.last (m + 1))
    (v : (D.obj (Opposite.op i)).obj d) :
    HEq ((D.map (homOfLE (Fin.le_last i)).op).app d
        (cast (congrArg (fun k ↦ (D.obj (Opposite.op k)).obj d) hi) v)) v := by
  subst hi
  have hmap : D.map (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 _ := by
    have : (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 (Opposite.op (Fin.last (m + 1))) :=
      Subsingleton.elim _ _
    rw [this, D.map_id]
  exact heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app hmap d) v)

/-- Final-fiber inclusion `(v_k)_! (A♭) ⟶ A♭ ⊗ Δ[k]♯` over `Δ[k]♯`. -/
private def markedFinalFiberInclusion (A : SSet.{u}) (k : ℕ) :
    (markedVertexInclusion (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)))).obj
        (MarkedSSet.flat.obj A) ⟶
      MarkedSSetOver.mk (MarkedSSet.flat.obj A ⊗ MarkedSSet.sharp.obj Δ[k]) (snd A Δ[k]) :=
  Over.homMk
    (lift (𝟙 (MarkedSSet.flat.obj A))
      (MarkedSSet.isTerminalSharpPoint.from (MarkedSSet.flat.obj A) ≫
        MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)))))
    (lift_snd _ _)

private theorem markedFinalFiberInclusion_left (A : SSet.{u}) (k : ℕ) :
    (markedFinalFiberInclusion A k).left =
      lift (𝟙 (MarkedSSet.flat.obj A))
        (MarkedSSet.isTerminalSharpPoint.from (MarkedSSet.flat.obj A) ≫
          MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ (Fin.last k)))) :=
  rfl

private theorem const_comp_lastCoface (m : ℕ) (j : Fin (m + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋m⦌ j ≫ SimplexCategory.δ (Fin.last (m + 1)) =
      SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc := by
  ext k
  change ((Fin.last (m + 1)).succAbove j).val = j.castSucc.val
  rw [congrFun Fin.succAbove_last j]

private theorem const_castSucc_comp_lastDegeneracy (m : ℕ) (j : Fin (m + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc ≫ SimplexCategory.σ (Fin.last m) =
      SimplexCategory.const ⦋0⦌ ⦋m⦌ j := by
  ext k
  have hδσ : SimplexCategory.δ (Fin.last (m + 1)) ≫ SimplexCategory.σ (Fin.last m) = 𝟙 ⦋m⦌ :=
    SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
  have h1 := congrArg (fun f : ⦋m⦌ ⟶ ⦋m⦌ ↦ (f.toOrderHom j).val) hδσ
  change ((SimplexCategory.σ (Fin.last m)).toOrderHom ((Fin.last (m + 1)).succAbove j)).val = j.val at h1
  rw [congrFun Fin.succAbove_last j] at h1
  exact h1

private theorem const_last_comp_lastDegeneracy (m : ℕ) :
    SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)) ≫ SimplexCategory.σ (Fin.last m) =
      SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) := by
  ext k
  change ((SimplexCategory.σ (Fin.last m)).toOrderHom (Fin.last (m + 1))).val = (Fin.last m).val
  simp [SimplexCategory.σ, Fin.predAbove]

private theorem markedAnodyne_markedFinalFiberInclusion (A : SSet.{u}) (k : ℕ) :
    MarkedSSet.markedAnodyne (markedFinalFiberInclusion A k).left := by
  let t : MarkedSSet.flat.obj A ⟶ MarkedSSet.flat.obj (Δ[0] : SSet.{u}) :=
    MarkedSSet.flat.map (stdSimplex.isTerminalObj₀.from A)
  let f1 : MarkedSSet.flat.obj A ⟶ MarkedSSet.flat.obj A ⊗ MarkedSSet.flat.obj (Δ[0] : SSet.{u}) :=
    lift (𝟙 (MarkedSSet.flat.obj A)) t
  let f2 : MarkedSSet.flat.obj A ⊗ MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⟶
      MarkedSSet.flat.obj A ⊗ MarkedSSet.sharp.obj Δ[k] :=
    MarkedSSet.flat.obj A ◁ MarkedSSet.markedFinalVertex k
  have : IsIso f1 := ⟨⟨fst (MarkedSSet.flat.obj A) (MarkedSSet.flat.obj (Δ[0] : SSet.{u})),
    lift_fst _ _, by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
      · apply MarkedSSet.hom_ext
        exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hEq : (markedFinalFiberInclusion A k).left = f1 ≫ f2 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [markedFinalFiberInclusion_left]
      dsimp only [f1, f2]
      rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · rw [markedFinalFiberInclusion_left]
      dsimp only [f1, f2]
      rw [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc]
      apply MarkedSSet.hom_ext
      change stdSimplex.isTerminalObj₀.from A ≫ _ = stdSimplex.isTerminalObj₀.from A ≫ _
      rfl
  rw [hEq]
  exact MarkedSSet.markedAnodyne.comp_mem f1 f2
    (MarkedSSet.markedAnodyne.of_isIso f1)
    (MarkedSSet.markedAnodyne_whiskerLeft (MarkedSSet.markedAnodyne_markedFinalVertex k)
      (MarkedSSet.flat.obj A))

private theorem markedTargetChange_inv_hom {S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (X : MarkedSSetOver S) :
    ((coherentMarkedStraighteningTargetChange φ i).inv.app X).hom =
      targetComparison φ i (Over.mk X.hom.hom) := by
  unfold coherentMarkedStraighteningTargetChange markedTargetChangeApp
    coherentStraighteningTargetChange
  simp only [Iso.symm_inv, NatIso.ofComponents_hom_app]
  rfl

/-! ## Section 1: Last-coface pushout of a Cartesian mapping simplex -/

section LastCofacePushout

/-- The flat-sharp product `A♭ ⊗ Δ[n]♯` viewed over `Δ[n]♯` via the second projection. -/
abbrev markedFlatSimplexOver (A : SSet.{u}) (n : ℕ) : MarkedSSetOver (Δ[n] : SSet.{u}) :=
  MarkedSSetOver.mk (MarkedSSet.flat.obj A ⊗ MarkedSSet.sharp.obj Δ[n]) (snd A Δ[n])

/-- The last-coface inclusion `A♭ ⊗ Δ[m]♯ ⟶ A♭ ⊗ Δ[m + 1]♯` over `Δ[m + 1]♯`. -/
def markedFlatSimplexLastCoface (A : SSet.{u}) (m : ℕ) :
    (Over.map (MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.δ (Fin.last (m + 1)))))).obj
        (markedFlatSimplexOver A m) ⟶
      markedFlatSimplexOver A (m + 1) :=
  Over.homMk
    (MarkedSSet.flat.obj A ◁ MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.δ (Fin.last (m + 1)))))
    (MarkedSSet.hom_ext (whiskerLeft_snd A (stdSimplex.map (SimplexCategory.δ (Fin.last (m + 1))))))

/-- The last-fiber product map `D(n)♭ ⊗ Δ[n]♯ ⟶ M^♮(D)` over `Δ[n]♯`. -/
def markedMappingSimplexFinalProductOver {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) :
    markedFlatSimplexOver (D.obj (op (Fin.last n))) n ⟶ markedCartesianMappingSimplexOver D :=
  Over.homMk (MarkedSSet.markedCartesianMappingSimplexFinalProductMap D)
    (MarkedSSet.hom_ext (cartesianMappingSimplexFinalProductMap_projection D))

/-- The last-coface restriction map `M^♮(D') ⟶ M^♮(D)` over `Δ[m + 1]♯`. -/
def markedMappingSimplexLastCofaceMap {m : ℕ} (D : (Fin (m + 2))ᵒᵖ ⥤ SSet.{u}) :
    (Over.map (MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.δ (Fin.last (m + 1)))))).obj
        (markedCartesianMappingSimplexOver
          ((SimplexCategory.δ (Fin.last (m + 1))).toOrderHom.toFunctor.op ⋙ D)) ⟶
      markedCartesianMappingSimplexOver D :=
  Over.homMk
    { hom := cartesianMappingSimplexMap D (SimplexCategory.δ (Fin.last (m + 1)))
      map_mem := fun {e} he ↦ by
        let δ := SimplexCategory.δ (Fin.last (m + 1))
        let w := SSet.yonedaEquiv e
        have he' : w.2 ∈ (D.obj (op (δ.toOrderHom (mappingSimplexLastVertex w.1)))).degenerate 1 := he
        change (SSet.yonedaEquiv (e ≫ cartesianMappingSimplexMap D δ)).2 ∈
          (D.obj (op (mappingSimplexLastVertex
            (SSet.yonedaEquiv (e ≫ cartesianMappingSimplexMap D δ)).1))).degenerate 1
        rw [SSet.yonedaEquiv_comp]
        exact he' }
    (MarkedSSet.hom_ext (isPullback_cartesianMappingSimplexMap D
      (SimplexCategory.δ (Fin.last (m + 1)))).w)

/-- The left vertical map `D(m + 1)♭ ⊗ Δ[m]♯ ⟶ M^♮(D')` in the last-coface pushout square. -/
def markedMappingSimplexLastFaceFinalMap {m : ℕ} (D : (Fin (m + 2))ᵒᵖ ⥤ SSet.{u}) :
    (Over.map (MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.δ (Fin.last (m + 1)))))).obj
        (markedFlatSimplexOver (D.obj (op (Fin.last (m + 1)))) m) ⟶
      (Over.map (MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.δ (Fin.last (m + 1)))))).obj
        (markedCartesianMappingSimplexOver
          ((SimplexCategory.δ (Fin.last (m + 1))).toOrderHom.toFunctor.op ⋙ D)) :=
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let D' := δ.toOrderHom.toFunctor.op ⋙ D
  let t : D.obj (op (Fin.last (m + 1))) ⟶ D'.obj (op (Fin.last m)) :=
    D.map (homOfLE (Fin.le_last (δ.toOrderHom (Fin.last m)))).op
  (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map
    (Over.homMk
      ((MarkedSSet.flat.map t ▷ MarkedSSet.sharp.obj Δ[m]) ≫
        MarkedSSet.markedCartesianMappingSimplexFinalProductMap D')
      (MarkedSSet.hom_ext (by
        change (t ▷ (Δ[m] : SSet.{u}) ≫ cartesianMappingSimplexFinalProductMap D') ≫
          cartesianMappingSimplexProjection D' = snd _ _
        rw [Category.assoc, cartesianMappingSimplexFinalProductMap_projection, whiskerRight_snd])))

private theorem mappingSimplexLastVertex_comp_lastCoface {d : SimplexCategory} {m : ℕ}
    (h : d ⟶ ⦋m⦌) :
    mappingSimplexLastVertex (h ≫ SimplexCategory.δ (Fin.last (m + 1))) =
      (mappingSimplexLastVertex h).castSucc :=
  congrFun Fin.succAbove_last (mappingSimplexLastVertex h)

private def factorThroughLastCoface {d : SimplexCategory} {m : ℕ}
    (h : d ⟶ ⦋m + 1⦌) (hh : mappingSimplexLastVertex h ≠ Fin.last (m + 1)) : d ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun k ↦ ⟨(h.toOrderHom k).val,
      Nat.lt_of_le_of_lt (h.toOrderHom.monotone (Fin.le_last k))
        (Fin.val_lt_last hh)⟩,
      fun _ _ hle ↦ h.toOrderHom.monotone hle⟩

private theorem factorThroughLastCoface_comp {d : SimplexCategory} {m : ℕ}
    (h : d ⟶ ⦋m + 1⦌) (hh : mappingSimplexLastVertex h ≠ Fin.last (m + 1)) :
    factorThroughLastCoface h hh ≫ SimplexCategory.δ (Fin.last (m + 1)) = h := by
  ext k
  change ((Fin.last (m + 1)).succAbove ((factorThroughLastCoface h hh).toOrderHom k)).val =
    (h.toOrderHom k).val
  rw [congrFun Fin.succAbove_last]
  rfl

private theorem factorThroughLastCoface_comp_lastCoface {d : SimplexCategory} {m : ℕ}
    (h₀ : d ⟶ ⦋m⦌) (hh : mappingSimplexLastVertex (h₀ ≫ SimplexCategory.δ (Fin.last (m + 1))) ≠ Fin.last (m + 1)) :
    factorThroughLastCoface (h₀ ≫ SimplexCategory.δ (Fin.last (m + 1))) hh = h₀ := by
  ext k
  change ((Fin.last (m + 1)).succAbove (h₀.toOrderHom k)).val = (h₀.toOrderHom k).val
  rw [congrFun Fin.succAbove_last]
  rfl

private theorem markedCartesianMappingSimplex_lastCoface_comm {m : ℕ}
    (D : (Fin (m + 2))ᵒᵖ ⥤ SSet.{u}) :
    markedFlatSimplexLastCoface (D.obj (op (Fin.last (m + 1)))) m ≫
        markedMappingSimplexFinalProductOver D =
      markedMappingSimplexLastFaceFinalMap D ≫ markedMappingSimplexLastCofaceMap D := by
  apply Over.OverMorphism.ext
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let f := stdSimplex.objEquiv t
  have h1 : stdSimplex.objEquiv ((stdSimplex.map δ).app d t) = f ≫ δ := by
    have ht : stdSimplex.objEquiv.symm f = t := Equiv.symm_apply_apply stdSimplex.objEquiv t
    rw [← ht, ← stdSimplex.objEquiv_symm_comp, Equiv.apply_symm_apply]
  change (cartesianMappingSimplexFinalProductMap D).app d (x, (stdSimplex.map δ).app d t) =
    (cartesianMappingSimplexMap D δ).app d
      ((cartesianMappingSimplexFinalProductMap (δ.toOrderHom.toFunctor.op ⋙ D)).app d
        ((D.map (homOfLE (Fin.le_last (δ.toOrderHom (Fin.last m)))).op).app d x, t))
  rw [cartesianMappingSimplexFinalProductMap_app, cartesianMappingSimplexFinalProductMap_app]
  refine Sigma.ext h1 ?_
  have hcomp : D.map (homOfLE (Fin.le_last (δ.toOrderHom (Fin.last m)))).op ≫
      D.map (δ.toOrderHom.toFunctor.op.map (homOfLE (Fin.le_last (mappingSimplexLastVertex f))).op) =
      D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex (f ≫ δ)))).op := by
    rw [← D.map_comp]
    exact congrArg D.map (Subsingleton.elim _ _)
  have heq : (D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex (f ≫ δ)))).op).app d x =
      (D.map (δ.toOrderHom.toFunctor.op.map (homOfLE (Fin.le_last (mappingSimplexLastVertex f))).op)).app d
        ((D.map (homOfLE (Fin.le_last (δ.toOrderHom (Fin.last m)))).op).app d x) := by
    rw [← hcomp]
    rfl
  generalize_proofs _ _
  have hcast : ∀ (g₁ g₂ : d.unop ⟶ ⦋m + 1⦌) (hg : g₁ = g₂),
      HEq ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex g₁))).op).app d x)
          ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex g₂))).op).app d x) := by
    intro g₁ g₂ hg; subst hg; rfl
  exact (hcast _ (f ≫ δ) h1).trans (heq_of_eq heq)

private theorem isPushout_cartesianMappingSimplex_lastCoface_hom {m : ℕ}
    (D : (Fin (m + 2))ᵒᵖ ⥤ SSet.{u}) :
    IsPushout
      (markedFlatSimplexLastCoface (D.obj (op (Fin.last (m + 1)))) m).left.hom
      (markedMappingSimplexLastFaceFinalMap D).left.hom
      (markedMappingSimplexFinalProductOver D).left.hom
      (markedMappingSimplexLastCofaceMap D).left.hom := by
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let D' := δ.toOrderHom.toFunctor.op ⋙ D
  let A := D.obj (op (Fin.last (m + 1)))
  have hw : (markedFlatSimplexLastCoface A m).left.hom ≫ (markedMappingSimplexFinalProductOver D).left.hom =
      (markedMappingSimplexLastFaceFinalMap D).left.hom ≫ (markedMappingSimplexLastCofaceMap D).left.hom :=
    congrArg (fun k ↦ k.left.hom) (markedCartesianMappingSimplex_lastCoface_comm D)
  apply IsPushout.of_forall_isPushout_app
  intro d
  have hwd : (markedFlatSimplexLastCoface A m).left.hom.app d ≫
      (markedMappingSimplexFinalProductOver D).left.hom.app d =
      (markedMappingSimplexLastFaceFinalMap D).left.hom.app d ≫
      (markedMappingSimplexLastCofaceMap D).left.hom.app d :=
    NatTrans.congr_app hw d
  refine ⟨⟨hwd⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ↾fun z ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s q hq1 hq2 ↦ ?_)⟩⟩
  · -- desc on z = ⟨h, y⟩
    exact if hh : mappingSimplexLastVertex z.1 = Fin.last (m + 1) then
      s.inl (cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hh) z.2, stdSimplex.objEquiv.symm z.1)
    else
      let h₀ := factorThroughLastCoface z.1 hh
      have hlast : mappingSimplexLastVertex z.1 = δ.toOrderHom (mappingSimplexLastVertex h₀) := by
        have := congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp z.1 hh)
        exact this.symm
      s.inr ⟨h₀, cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hlast) z.2⟩
  · -- fac_left
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    let h := stdSimplex.objEquiv t
    have happ : ((markedMappingSimplexFinalProductOver D).left.hom.app d) (x, t) =
        ⟨h, (D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex h))).op).app d x⟩ :=
      cartesianMappingSimplexFinalProductMap_app D d x t
    change (if hh : mappingSimplexLastVertex (((markedMappingSimplexFinalProductOver D).left.hom.app d) (x, t)).1 =
          Fin.last (m + 1) then
        s.inl (cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hh)
          (((markedMappingSimplexFinalProductOver D).left.hom.app d) (x, t)).2,
          stdSimplex.objEquiv.symm (((markedMappingSimplexFinalProductOver D).left.hom.app d) (x, t)).1)
      else
        let h₀ := factorThroughLastCoface (((markedMappingSimplexFinalProductOver D).left.hom.app d) (x, t)).1 hh
        s.inr ⟨h₀, cast (congrArg (fun k ↦ (D.obj (op k)).obj d)
          (congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp _ hh)).symm)
          (((markedMappingSimplexFinalProductOver D).left.hom.app d) (x, t)).2⟩) = s.inl (x, t)
    rw [happ]
    split_ifs with hh
    · have hId : cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hh)
          ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex h))).op).app d x) = x := by
        have h1 : ∀ (i : Fin (m + 2)) (hi : i = Fin.last (m + 1)),
            cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hi)
              ((D.map (homOfLE (Fin.le_last i)).op).app d x) = x := by
          intro i hi; subst hi
          have hmap : D.map (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 _ := by
            have : (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 (op (Fin.last (m + 1))) :=
              Subsingleton.elim _ _
            rw [this, D.map_id]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hmap d) x
        exact h1 _ hh
      rw [hId, Equiv.symm_apply_apply]
    · let h₀ := factorThroughLastCoface h hh
      let t₀ : (Δ[m] : SSet.{u}).obj d := stdSimplex.objEquiv.symm h₀
      have ht : (stdSimplex.map δ).app d t₀ = t := by
        change (stdSimplex.map δ).app d (stdSimplex.objEquiv.symm h₀) = t
        rw [← stdSimplex.objEquiv_symm_comp, factorThroughLastCoface_comp, Equiv.symm_apply_apply]
      let p₀ : ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
          (markedFlatSimplexOver A m)).left.obj.obj d := (x, t₀)
      have hcond := ConcreteCategory.congr_hom s.condition p₀
      have hlhs : ((markedFlatSimplexLastCoface A m).left.hom.app d) p₀ = (x, t) :=
        Prod.ext rfl ht
      have hval : (⟨h₀, cast (congrArg (fun k ↦ (D.obj (op k)).obj d)
            (congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp h hh)).symm)
            ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex h))).op).app d x)⟩ :
            (cartesianMappingSimplex D').obj d) =
          ((markedMappingSimplexLastFaceFinalMap D).left.hom.app d) p₀ := by
        have hcomp : ((markedMappingSimplexLastCofaceMap D).left.hom.app d)
            (((markedMappingSimplexLastFaceFinalMap D).left.hom.app d) p₀) =
            ((markedMappingSimplexFinalProductOver D).left.hom.app d) (x, t) := by
          have := ConcreteCategory.congr_hom hwd p₀
          rw [types_comp_apply, types_comp_apply, hlhs] at this
          exact this.symm
        change (⟨h₀ ≫ δ, (((markedMappingSimplexLastFaceFinalMap D).left.hom.app d) p₀).2⟩ :
          (cartesianMappingSimplex D).obj d) = ⟨h, _⟩ at hcomp
        have hf0 : (((markedMappingSimplexLastFaceFinalMap D).left.hom.app d) p₀).1 = h₀ :=
          Equiv.apply_symm_apply stdSimplex.objEquiv.{u} h₀
        refine Sigma.ext hf0.symm ?_
        have hcomp2 := (Sigma.mk.inj_iff.mp hcomp).2
        have hcast_heq : ∀ {a b : Fin (m + 2)} (hab : a = b) (v : (D.obj (op a)).obj d),
            HEq (cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hab) v) v := by
          intro a b hab v; subst hab; rfl
        exact (hcast_heq (congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp h hh)).symm
          ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex h))).op).app d x)).trans hcomp2.symm
      change s.inr ⟨h₀, _⟩ = s.inl (x, t)
      rw [hval]
      have hcond' : s.inl ((markedFlatSimplexLastCoface A m).left.hom.app d p₀) =
          s.inr ((markedMappingSimplexLastFaceFinalMap D).left.hom.app d p₀) := hcond
      rw [hlhs] at hcond'
      exact hcond'.symm
  · -- fac_right
    apply ConcreteCategory.hom_ext
    rintro ⟨h₀, y⟩
    have hh : mappingSimplexLastVertex (h₀ ≫ δ) ≠ Fin.last (m + 1) := by
      rw [mappingSimplexLastVertex_comp_lastCoface]
      exact Fin.castSucc_ne_last _
    change (if hh' : mappingSimplexLastVertex (h₀ ≫ δ) = Fin.last (m + 1) then _ else _) = s.inr ⟨h₀, y⟩
    split_ifs with hh'
    · exact False.elim (hh hh')
    · have heq : (⟨factorThroughLastCoface (h₀ ≫ δ) hh',
          cast (congrArg (fun k ↦ (D.obj (op k)).obj d)
            (congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp (h₀ ≫ δ) hh')).symm) y⟩ :
            (cartesianMappingSimplex D').obj d) = ⟨h₀, y⟩ := by
        refine Sigma.ext (factorThroughLastCoface_comp_lastCoface h₀ hh') ?_
        have hcast_heq : ∀ {a b : Fin (m + 2)} (hab : a = b) (v : (D.obj (op a)).obj d),
            HEq (cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hab) v) v := by
          intro a b hab v; subst hab; rfl
        exact hcast_heq (congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp (h₀ ≫ δ) hh')).symm y
      exact congrArg s.inr heq
  · -- uniq
    apply ConcreteCategory.hom_ext
    rintro ⟨h, y⟩
    change q ⟨h, y⟩ = if hh : mappingSimplexLastVertex h = Fin.last (m + 1) then _ else _
    split_ifs with hh
    · let y' : A.obj d := cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hh) y
      let p1 : (markedFlatSimplexOver A (m + 1)).left.obj.obj d := (y', stdSimplex.objEquiv.symm h)
      have hsrc : ((markedMappingSimplexFinalProductOver D).left.hom.app d) p1 = ⟨h, y⟩ := by
        change (cartesianMappingSimplexFinalProductMap D).app d (y', stdSimplex.objEquiv.symm h) = ⟨h, y⟩
        rw [cartesianMappingSimplexFinalProductMap_app]
        refine Sigma.ext (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} h) ?_
        have hgen : ∀ (g : d.unop ⟶ ⦋m + 1⦌) (hg : g = h),
            HEq ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex g))).op).app d y') y := by
          intro g hg; subst hg; exact lastDiagramMap_cast D d hh y
        exact hgen _ (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} h)
      exact (congrArg q hsrc.symm).trans (ConcreteCategory.congr_hom hq1 p1)
    · let h₀ := factorThroughLastCoface h hh
      have hlast : mappingSimplexLastVertex h = δ.toOrderHom (mappingSimplexLastVertex h₀) :=
        (congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp h hh)).symm
      let y₀ : (D'.obj (op (mappingSimplexLastVertex h₀))).obj d :=
        cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hlast) y
      have hsrc : ((markedMappingSimplexLastCofaceMap D).left.hom.app d) ⟨h₀, y₀⟩ = ⟨h, y⟩ := by
        refine Sigma.ext (factorThroughLastCoface_comp h hh) ?_
        have hcast_heq : ∀ {a b : Fin (m + 2)} (hab : a = b) (v : (D.obj (op a)).obj d),
            HEq (cast (congrArg (fun k ↦ (D.obj (op k)).obj d) hab) v) v := by
          intro a b hab v; subst hab; rfl
        exact hcast_heq hlast y
      exact (congrArg q hsrc.symm).trans (ConcreteCategory.congr_hom hq2 ⟨h₀, y₀⟩)

/-- The last-coface decomposition of a Cartesian mapping simplex is a pushout in
`MarkedSSetOver Δ[m + 1]`. -/
theorem isPushout_markedCartesianMappingSimplex_lastCoface {m : ℕ}
    (D : (Fin (m + 2))ᵒᵖ ⥤ SSet.{u}) :
    IsPushout
      (markedFlatSimplexLastCoface (D.obj (op (Fin.last (m + 1)))) m)
      (markedMappingSimplexLastFaceFinalMap D)
      (markedMappingSimplexFinalProductOver D)
      (markedMappingSimplexLastCofaceMap D) := by
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let D' := δ.toOrderHom.toFunctor.op ⋙ D
  let A := D.obj (op (Fin.last (m + 1)))
  have hM : IsPushout
      (markedFlatSimplexLastCoface A m).left
      (markedMappingSimplexLastFaceFinalMap D).left
      (markedMappingSimplexFinalProductOver D).left
      (markedMappingSimplexLastCofaceMap D).left := by
    apply MarkedSSet.isPushout_of_isPushout_hom (isPushout_cartesianMappingSimplex_lastCoface_hom D)
    intro e he
    let w := SSet.yonedaEquiv e
    have hw : w.2 ∈ (D.obj (op (mappingSimplexLastVertex w.1))).degenerate 1 := he
    by_cases hh : mappingSimplexLastVertex w.1 = Fin.last (m + 1)
    · left
      let y' : A _⦋1⦌ := cast (congrArg (fun k ↦ (D.obj (op k)) _⦋1⦌) hh) w.2
      have hy' : y' ∈ A.degenerate 1 := by
        have hgen : ∀ (i : Fin (m + 2)) (hi : i = Fin.last (m + 1)) (v : (D.obj (op i)) _⦋1⦌),
            v ∈ (D.obj (op i)).degenerate 1 →
              cast (congrArg (fun k ↦ (D.obj (op k)) _⦋1⦌) hi) v ∈ A.degenerate 1 := by
          intro i hi v hv; subst hi; exact hv
        exact hgen _ hh w.2 hw
      simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hy'
      obtain ⟨k₀, v, hv⟩ := hy'
      have hk₀ : k₀ = 0 := Fin.eq_zero k₀
      subst hk₀
      let e' : (Δ[1] : SSet.{u}) ⟶ A ⊗ Δ[m + 1] :=
        SSet.yonedaEquiv.symm (y', stdSimplex.objEquiv.symm w.1)
      refine ⟨e', ⟨⟨v, ?_⟩, trivial⟩, ?_⟩
      · apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_const_one]
        change A.σ 0 v = (SSet.yonedaEquiv (e' ≫ fst A Δ[m + 1]))
        rw [SSet.yonedaEquiv_comp]
        change A.σ 0 v = (SSet.yonedaEquiv e').1
        rw [Equiv.apply_symm_apply]
        exact hv
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        change (cartesianMappingSimplexFinalProductMap D).app (op ⦋1⦌) (SSet.yonedaEquiv e') = w
        rw [Equiv.apply_symm_apply, cartesianMappingSimplexFinalProductMap_app]
        refine Sigma.ext (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} w.1) ?_
        have hgen : ∀ (g : ⦋1⦌ ⟶ ⦋m + 1⦌) (hg : g = w.1),
            HEq ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex g))).op).app (op ⦋1⦌) y') w.2 := by
          intro g hg; subst hg; exact lastDiagramMap_cast D (op ⦋1⦌) hh w.2
        exact hgen _ (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} w.1)
    · right; left
      let h₀ := factorThroughLastCoface w.1 hh
      have hlast : mappingSimplexLastVertex w.1 = δ.toOrderHom (mappingSimplexLastVertex h₀) :=
        (congrArg mappingSimplexLastVertex (factorThroughLastCoface_comp w.1 hh)).symm
      let y₀ : (D'.obj (op (mappingSimplexLastVertex h₀))) _⦋1⦌ :=
        cast (congrArg (fun k ↦ (D.obj (op k)) _⦋1⦌) hlast) w.2
      let e' : (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex D' :=
        SSet.yonedaEquiv.symm ⟨h₀, y₀⟩
      refine ⟨e', ?_, ?_⟩
      · change e' ∈ cartesianMappingSimplexMarkedEdges D'
        rw [cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm]
        have hgen : ∀ (i j : Fin (m + 2)) (hij : i = j) (v : (D.obj (op i)) _⦋1⦌),
            v ∈ (D.obj (op i)).degenerate 1 →
              cast (congrArg (fun k ↦ (D.obj (op k)) _⦋1⦌) hij) v ∈ (D.obj (op j)).degenerate 1 := by
          intro i j hij v hv; subst hij; exact hv
        exact hgen _ _ hlast w.2 hw
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        change (cartesianMappingSimplexMap D δ).app (op ⦋1⦌)
            (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (⟨h₀, y₀⟩ : (cartesianMappingSimplex D') _⦋1⦌))) = w
        rw [Equiv.apply_symm_apply]
        refine Sigma.ext (factorThroughLastCoface_comp w.1 hh) ?_
        have hcast_heq : ∀ {a b : Fin (m + 2)} (hab : a = b) (v : (D.obj (op a)) _⦋1⦌),
            HEq (cast (congrArg (fun k ↦ (D.obj (op k)) _⦋1⦌) hab) v) v := by
          intro a b hab v; subst hab; rfl
        exact hcast_heq hlast w.2
  refine ⟨⟨markedCartesianMappingSimplex_lastCoface_comm D⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ Over.homMk
      (hM.desc s.inl.left s.inr.left (congrArg CommaMorphism.left s.condition))
      (hM.hom_ext
        (by rw [hM.inl_desc_assoc, Over.w s.inl, Over.w (markedMappingSimplexFinalProductOver D)])
        (by rw [hM.inr_desc_assoc, Over.w s.inr, Over.w (markedMappingSimplexLastCofaceMap D)])))
      (fun s ↦ Over.OverMorphism.ext (hM.inl_desc _ _ _))
      (fun s ↦ Over.OverMorphism.ext (hM.inr_desc _ _ _))
      (fun s m hm1 hm2 ↦ Over.OverMorphism.ext (hM.hom_ext
        ((congrArg CommaMorphism.left hm1).trans (hM.inl_desc _ _ _).symm)
        ((congrArg CommaMorphism.left hm2).trans (hM.inr_desc _ _ _).symm)))⟩⟩

end LastCofacePushout

/-! ## Section 2: Fiber comparison reduction and compatibility with the last coface -/

section FiberComparisonReduction

/-- The unit of `markedVertexInclusion s ⊣ markedVertexFiber s` is always an isomorphism. -/
theorem isIso_markedVertexAdjunction_unit {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S)
    (M : MarkedSSet.{u}) :
    IsIso ((markedVertexAdjunction s).unit.app M) := by
  refine ⟨⟨pullback.fst ((markedVertexInclusion s).obj M).hom (MarkedSSet.sharp.map s), ?_, ?_⟩⟩
  · exact pullback.lift_fst _ _ _
  · apply pullback.hom_ext
    · change pullback.fst _ _ ≫ pullback.lift (𝟙 M) _ _ ≫ pullback.fst _ _ =
        𝟙 _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _

/-- The vertex fiber of the counit `(markedVertexAdjunction s).counit.app X` is an isomorphism. -/
theorem isIso_markedVertexFiber_map_counit {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S)
    (X : MarkedSSetOver S) :
    IsIso ((markedVertexFiber s).map ((markedVertexAdjunction s).counit.app X)) := by
  have htri := (markedVertexAdjunction s).right_triangle_components X
  have : IsIso ((markedVertexAdjunction s).unit.app ((markedVertexFiber s).obj X)) :=
    isIso_markedVertexAdjunction_unit s _
  have : IsIso ((markedVertexAdjunction s).unit.app ((markedVertexFiber s).obj X) ≫
      (markedVertexFiber s).map ((markedVertexAdjunction s).counit.app X)) := by
    rw [htri]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_left
    ((markedVertexAdjunction s).unit.app ((markedVertexFiber s).obj X)) _

private theorem absoluteCartesianEquivalences_of_isIso_local
    {A B : MarkedSSet.{u}} (e : A ⟶ B) [IsIso e] :
    MarkedSSet.absoluteCartesianEquivalences e := by
  obtain ⟨MM, _, hMW, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := MM
  rw [← hMW]
  exact (weakEquivalences MarkedSSet.{u}).of_isIso e

private theorem absoluteCartesianEquivalences_iff_of_iso_left
    {A B C : MarkedSSet.{u}} (e : A ⟶ B) [IsIso e] (f : B ⟶ C) :
    MarkedSSet.absoluteCartesianEquivalences (e ≫ f) ↔
      MarkedSSet.absoluteCartesianEquivalences f := by
  constructor
  · intro h
    exact MarkedSSet.absoluteCartesianEquivalences.of_precomp e f
      (absoluteCartesianEquivalences_of_isIso_local e) h
  · intro h
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem e f
      (absoluteCartesianEquivalences_of_isIso_local e) h

private theorem absoluteCartesianEquivalences_iff_of_iso_right
    {A B C : MarkedSSet.{u}} (f : A ⟶ B) (e : B ⟶ C) [IsIso e] :
    MarkedSSet.absoluteCartesianEquivalences (f ≫ e) ↔
      MarkedSSet.absoluteCartesianEquivalences f := by
  constructor
  · intro h
    exact MarkedSSet.absoluteCartesianEquivalences.of_postcomp f e
      (absoluteCartesianEquivalences_of_isIso_local e) h
  · intro h
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem f e h
      (absoluteCartesianEquivalences_of_isIso_local e)

private theorem isIso_inl_of_isPushout_of_isIso_g {C : Type*} [Category C]
    {A B X Y : C} {f : A ⟶ B} {g : A ⟶ X} {inl : B ⟶ Y} {inr : X ⟶ Y}
    (sq : IsPushout f g inl inr) [IsIso g] : IsIso inl :=
  ⟨⟨sq.desc (𝟙 B) (inv g ≫ f) (by rw [Category.comp_id, IsIso.hom_inv_id_assoc]),
    sq.inl_desc _ _ _,
    sq.hom_ext (by rw [sq.inl_desc_assoc, Category.id_comp, Category.comp_id])
      (by rw [sq.inr_desc_assoc, Category.comp_id, Category.assoc, sq.w, IsIso.inv_hom_id_assoc])⟩⟩

/-- Over `Δ[n]`, `ψ_i^X` is an absolute Cartesian equivalence if and only if the `i`-th component
of `St⁺((markedVertexAdjunction s_i).counit.app X)` is an absolute Cartesian equivalence. -/
theorem absoluteCartesianEquivalences_fiberComparison_iff_counit {n : ℕ} (i : Fin (n + 1))
    (X : MarkedSSetOver (Δ[n] : SSet.{u})) :
    let s := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    MarkedSSet.absoluteCartesianEquivalences
      (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj Δ[n])) s X) ↔
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj Δ[n]))).map
          ((markedVertexAdjunction s).counit.app X))
        (vertexLabel (𝟙 (coherentRealization.obj Δ[n])) s)) := by
  intro s
  have : Mono s := mono_vertexMap i
  have hnat := markedStraighteningFiberComparison_naturality
    (𝟙 (coherentRealization.obj Δ[n])) s ((markedVertexAdjunction s).counit.app X)
  have : IsIso ((markedVertexFiber s).map ((markedVertexAdjunction s).counit.app X)) :=
    isIso_markedVertexFiber_map_counit s X
  have : IsIso (markedPointStraighteningFunctor.map
      ((markedVertexFiber s).map ((markedVertexAdjunction s).counit.app X))) := inferInstance
  have : IsIso (markedStraighteningFiberComparison
      (𝟙 (coherentRealization.obj Δ[n])) s
      ((markedVertexInclusion s).obj ((markedVertexFiber s).obj X))) :=
    isIso_markedStraighteningFiberComparison_vertexInclusion s
      (coherentRealization_stdSimplex_end_subsingleton i) _
  have hnat' : markedPointStraighteningFunctor.map
        ((markedVertexFiber s).map ((markedVertexAdjunction s).counit.app X)) ≫
      markedStraighteningFiberComparison (𝟙 (coherentRealization.obj Δ[n])) s X =
    markedStraighteningFiberComparison (𝟙 (coherentRealization.obj Δ[n])) s
        ((markedVertexInclusion s).obj ((markedVertexFiber s).obj X)) ≫
      MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj Δ[n]))).map
          ((markedVertexAdjunction s).counit.app X))
        (vertexLabel (𝟙 (coherentRealization.obj Δ[n])) s) := hnat
  have h1 := (absoluteCartesianEquivalences_iff_of_iso_left
    (markedPointStraighteningFunctor.map
      ((markedVertexFiber s).map ((markedVertexAdjunction s).counit.app X)))
    (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj Δ[n])) s X)).symm
  rw [hnat', absoluteCartesianEquivalences_iff_of_iso_left] at h1
  exact h1

/-- Pushing an object over `Δ[m]` forward along the last coface `δ (Fin.last (m + 1))` preserves
the condition that `ψ_j^Y` is an absolute Cartesian equivalence. -/
theorem absoluteCartesianEquivalences_fiberComparison_of_overMap_lastCoface {m : ℕ}
    (j : Fin (m + 1)) (Y : MarkedSSetOver (Δ[m] : SSet.{u}))
    (hY : MarkedSSet.absoluteCartesianEquivalences
      (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj Δ[m]))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) Y)) :
    MarkedSSet.absoluteCartesianEquivalences
      (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj Δ[m + 1]))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc))
        ((Over.map (MarkedSSet.sharp.map (stdSimplex.map (SimplexCategory.δ (Fin.last (m + 1)))))).obj Y)) := by
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let σ := SimplexCategory.σ (Fin.last m)
  let s₀ := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)
  let s := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc)
  have hs : s₀ ≫ stdSimplex.map δ = s := by
    rw [← stdSimplex.map_comp]
    congr 1
    ext k
    change ((Fin.last (m + 1)).succAbove j).val = j.castSucc.val
    rw [congrFun Fin.succAbove_last j]
  have hδσ : δ ≫ σ = 𝟙 ⦋m⦌ := SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
  have hσδ : stdSimplex.map δ ≫ stdSimplex.map σ = 𝟙 (Δ[m] : SSet.{u}) := by
    rw [← stdSimplex.map_comp, hδσ, CategoryTheory.Functor.map_id stdSimplex ⦋m⦌]
  let i := coherentRealization.map (stdSimplex.map δ)
  let r := coherentRealization.map (stdSimplex.map σ)
  have hir : i ≫ r = 𝟙 _ := by
    change coherentRealization.map (stdSimplex.map δ) ≫ coherentRealization.map (stdSimplex.map σ) = _
    rw [← coherentRealization.map_comp, hσδ, coherentRealization.map_id]
  let y_j := vertexLabel (𝟙 (coherentRealization.obj (Δ[m] : SSet.{u}))) s₀
  let x_j := vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u}))) s
  have hxy : i.obj y_j = x_j := by
    change (coherentRealization.map s₀ ≫ coherentRealization.map (stdSimplex.map δ)).obj
      straighteningPointObject = (coherentRealization.map s).obj straighteningPointObject
    rw [← coherentRealization.map_comp, hs]
  let M := (markedVertexFiber s₀).obj Y
  let q : (markedVertexInclusion s₀).obj M ⟶ Y := (markedVertexAdjunction s₀).counit.app Y
  have hq : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map q) y_j) :=
    (absoluteCartesianEquivalences_fiberComparison_iff_counit j Y).1 hY
  let adj := MarkedSimplicialPresheafDiagram.extendAdjunction i
  have hnatUnit := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k y_j)
    (adj.unit.naturality ((coherentMarkedStraighteningFunctor (𝟙 _)).map q))
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (adj.unit.app ((coherentMarkedStraighteningFunctor (𝟙 _)).obj ((markedVertexInclusion s₀).obj M))) y_j) :=
    isIso_extendUnit_of_retract i r hir y_j (coherentRealization_lastFace_isIso_map m y_j) _
  have : IsIso (MarkedSimplicialPresheafDiagram.component
      (adj.unit.app ((coherentMarkedStraighteningFunctor (𝟙 _)).obj Y)) y_j) :=
    isIso_extendUnit_of_retract i r hir y_j (coherentRealization_lastFace_isIso_map m y_j) _
  have hExtq : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extend i).map
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map q)) (i.obj y_j)) := by
    have h1 : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict i).map
            ((MarkedSimplicialPresheafDiagram.extend i).map
              ((coherentMarkedStraighteningFunctor (𝟙 _)).map q))) y_j) := by
      have hcomm : MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map q) y_j ≫
            MarkedSimplicialPresheafDiagram.component
              (adj.unit.app ((coherentMarkedStraighteningFunctor (𝟙 _)).obj Y)) y_j =
          MarkedSimplicialPresheafDiagram.component
              (adj.unit.app ((coherentMarkedStraighteningFunctor (𝟙 _)).obj ((markedVertexInclusion s₀).obj M))) y_j ≫
            MarkedSimplicialPresheafDiagram.component
              ((MarkedSimplicialPresheafDiagram.restrict i).map
                ((MarkedSimplicialPresheafDiagram.extend i).map
                  ((coherentMarkedStraighteningFunctor (𝟙 _)).map q))) y_j := by
        have hL1 := (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map_comp
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map q)
          (adj.unit.app ((coherentMarkedStraighteningFunctor (𝟙 _)).obj Y))
        have hR1 := (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map_comp
          (adj.unit.app ((coherentMarkedStraighteningFunctor (𝟙 _)).obj ((markedVertexInclusion s₀).obj M)))
          ((MarkedSimplicialPresheafDiagram.restrict i).map
            ((MarkedSimplicialPresheafDiagram.extend i).map
              ((coherentMarkedStraighteningFunctor (𝟙 _)).map q)))
        exact hL1.symm.trans (hnatUnit.trans hR1)
      have hL : MarkedSSet.absoluteCartesianEquivalences
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map q) y_j ≫
            MarkedSimplicialPresheafDiagram.component
              (adj.unit.app ((coherentMarkedStraighteningFunctor (𝟙 _)).obj Y)) y_j) :=
        (absoluteCartesianEquivalences_iff_of_iso_right _ _).2 hq
      rw [hcomm] at hL
      exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).1 hL
    have hEq := restrict_component_eqToHom_local i
      ((MarkedSimplicialPresheafDiagram.extend i).map
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map q)) y_j
    have h1' : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict i).map
            ((MarkedSimplicialPresheafDiagram.extend i).map
              ((coherentMarkedStraighteningFunctor (𝟙 _)).map q))) y_j ≫
          eqToHom (MarkedSimplicialPresheafDiagram.restrict_value i _ y_j)) :=
      (absoluteCartesianEquivalences_iff_of_iso_right _ _).2 h1
    rw [hEq] at h1'
    exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).1 h1'
  -- Transport along SourceChange ≪≫ eqToIso ≪≫ TargetChange
  let e : Over.map (MarkedSSet.sharp.map (stdSimplex.map δ)) ⋙
      coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj Δ[m + 1])) ≅
      coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj Δ[m])) ⋙
        MarkedSimplicialPresheafDiagram.extend i :=
    coherentMarkedStraighteningSourceChange (stdSimplex.map δ) (𝟙 _) ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor
        ((Category.comp_id i).trans (Category.id_comp i).symm)) ≪≫
      coherentMarkedStraighteningTargetChange (𝟙 _) i
  have hPush : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map
          ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map q)) x_j) := by
    have hnatE := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k (i.obj y_j))
      (e.hom.naturality q)
    have hcomm : MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map
            ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map q)) (i.obj y_j) ≫
          MarkedSimplicialPresheafDiagram.component (e.hom.app Y) (i.obj y_j) =
        MarkedSimplicialPresheafDiagram.component (e.hom.app ((markedVertexInclusion s₀).obj M)) (i.obj y_j) ≫
          MarkedSimplicialPresheafDiagram.component
            ((MarkedSimplicialPresheafDiagram.extend i).map
              ((coherentMarkedStraighteningFunctor (𝟙 _)).map q)) (i.obj y_j) := by
      have hL1 := (MarkedSimplicialPresheafDiagram.evaluateAt (i.obj y_j)).map_comp
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map
          ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map q)) (e.hom.app Y)
      have hR1 := (MarkedSimplicialPresheafDiagram.evaluateAt (i.obj y_j)).map_comp
        (e.hom.app ((markedVertexInclusion s₀).obj M))
        ((MarkedSimplicialPresheafDiagram.extend i).map
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map q))
      exact hL1.symm.trans (hnatE.trans hR1)
    have : IsIso (MarkedSimplicialPresheafDiagram.component (e.hom.app Y) (i.obj y_j)) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt (i.obj y_j)).map_isIso (e.hom.app Y)
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        (e.hom.app ((markedVertexInclusion s₀).obj M)) (i.obj y_j)) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt (i.obj y_j)).map_isIso
        (e.hom.app ((markedVertexInclusion s₀).obj M))
    have hR : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
            (e.hom.app ((markedVertexInclusion s₀).obj M)) (i.obj y_j) ≫
          MarkedSimplicialPresheafDiagram.component
            ((MarkedSimplicialPresheafDiagram.extend i).map
              ((coherentMarkedStraighteningFunctor (𝟙 _)).map q)) (i.obj y_j)) :=
      (absoluteCartesianEquivalences_iff_of_iso_left _ _).2 hExtq
    rw [← hcomm] at hR
    have hL := (absoluteCartesianEquivalences_iff_of_iso_right _ _).1 hR
    have hgen : ∀ (z : coherentRealization.obj (Δ[m + 1] : SSet.{u})) (hz : i.obj y_j = z),
        MarkedSSet.absoluteCartesianEquivalences
          (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map
              ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map q)) z) := by
      intro z hz; subst hz; exact hL
    exact hgen x_j hxy
  -- Identify `(Over.map δ♯).obj ((markedVertexInclusion s₀).obj M)` with `(markedVertexInclusion s).obj M`
  let eObj : (markedVertexInclusion s).obj M ≅
      (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj ((markedVertexInclusion s₀).obj M) :=
    Over.isoMk (Iso.refl M) (by
      change 𝟙 M ≫ (MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map s₀) ≫
          MarkedSSet.sharp.map (stdSimplex.map δ) =
        MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map s
      rw [Category.id_comp, Category.assoc, ← MarkedSSet.sharp.map_comp, hs])
  let q' : (markedVertexInclusion s).obj M ⟶
      (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj Y :=
    eObj.hom ≫ (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map q
  have : IsIso ((markedVertexFiber s).map q') := by
    let Y' := (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj Y
    have : Mono (MarkedSSet.sharp.map (stdSimplex.map δ)) := by
      refine ⟨fun {Z} f g hfg ↦ ?_⟩
      have h1 := congrArg (· ≫ MarkedSSet.sharp.map (stdSimplex.map σ)) hfg
      rw [Category.assoc, Category.assoc, ← MarkedSSet.sharp.map_comp, hσδ,
        MarkedSSet.sharp.map_id, Category.comp_id, Category.comp_id] at h1
      exact h1
    let l1 : (markedVertexFiber s).obj Y' ⟶ M :=
      pullback.lift (pullback.fst Y'.hom (MarkedSSet.sharp.map s))
        (pullback.snd Y'.hom (MarkedSSet.sharp.map s))
        ((cancel_mono (MarkedSSet.sharp.map (stdSimplex.map δ))).1 (by
          change (pullback.fst Y'.hom (MarkedSSet.sharp.map s) ≫ Y.hom) ≫
              MarkedSSet.sharp.map (stdSimplex.map δ) =
            (pullback.snd Y'.hom (MarkedSSet.sharp.map s) ≫ MarkedSSet.sharp.map s₀) ≫
              MarkedSSet.sharp.map (stdSimplex.map δ)
          rw [Category.assoc, Category.assoc, ← MarkedSSet.sharp.map_comp, hs]
          exact pullback.condition (f := Y'.hom) (g := MarkedSSet.sharp.map s)))
    let invF : (markedVertexFiber s).obj Y' ⟶ (markedVertexFiber s).obj ((markedVertexInclusion s).obj M) :=
      pullback.lift l1 (pullback.snd Y'.hom (MarkedSSet.sharp.map s))
        (MarkedSSet.hom_ext (by
          change l1.hom ≫ (stdSimplex.isTerminalObj₀.from M.obj ≫ s) =
            (pullback.snd Y'.hom (MarkedSSet.sharp.map s)).hom ≫ s
          rw [← Category.assoc]
          exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
    have hq'left : q'.left = pullback.fst Y.hom (MarkedSSet.sharp.map s₀) := by
      change 𝟙 M ≫ pullback.fst Y.hom (MarkedSSet.sharp.map s₀) = _
      exact Category.id_comp _
    have hfib_fst : (markedVertexFiber s).map q' ≫ pullback.fst Y'.hom (MarkedSSet.sharp.map s) =
        pullback.fst ((markedVertexInclusion s).obj M).hom (MarkedSSet.sharp.map s) ≫ q'.left :=
      pullback.lift_fst _ _ _
    have hinv_fst : invF ≫ pullback.fst ((markedVertexInclusion s).obj M).hom (MarkedSSet.sharp.map s) = l1 :=
      pullback.lift_fst _ _ _
    have hl1_fst : l1 ≫ pullback.fst Y.hom (MarkedSSet.sharp.map s₀) =
        pullback.fst Y'.hom (MarkedSSet.sharp.map s) :=
      pullback.lift_fst _ _ _
    refine ⟨⟨invF, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · apply pullback.hom_ext
        · rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc invF, hinv_fst,
            hl1_fst, hfib_fst, hq'left]
        · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
      · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
    · apply pullback.hom_ext
      · rw [Category.id_comp, Category.assoc, hfib_fst, hq'left, ← Category.assoc,
          hinv_fst, hl1_fst]
      · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
  have : Mono s := mono_vertexMap j.castSucc
  have hnatq' := markedStraighteningFiberComparison_naturality
    (𝟙 (coherentRealization.obj Δ[m + 1])) s q'
  have : IsIso (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj Δ[m + 1])) s
      ((markedVertexInclusion s).obj M)) :=
    isIso_markedStraighteningFiberComparison_vertexInclusion s
      (coherentRealization_stdSimplex_end_subsingleton j.castSucc) M
  have : IsIso (markedPointStraighteningFunctor.map ((markedVertexFiber s).map q')) :=
    inferInstance
  have hStq' : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map q') x_j) := by
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map eObj.hom) x_j) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt x_j).map_isIso
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map eObj.hom)
    have hcomp : MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map q') x_j =
      MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map eObj.hom) x_j ≫
      MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map
          ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map q)) x_j := by
      change (MarkedSimplicialPresheafDiagram.evaluateAt x_j).map
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eObj.hom ≫ _)) = _
      rw [(coherentMarkedStraighteningFunctor (𝟙 _)).map_comp,
        (MarkedSimplicialPresheafDiagram.evaluateAt x_j).map_comp]
      rfl
    rw [hcomp]
    exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).2 hPush
  have hR : MarkedSSet.absoluteCartesianEquivalences
      (markedStraighteningFiberComparison (𝟙 _) s ((markedVertexInclusion s).obj M) ≫
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map q') x_j) :=
    (absoluteCartesianEquivalences_iff_of_iso_left _ _).2 hStq'
  rw [← hnatq'] at hR
  exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).1 hR

end FiberComparisonReduction

/-! ## Section 3: Pushforward along `σ_m` and the last-coface retraction lemma -/

section LastCofaceRetraction

/-- Canonical pushforward comparison `St⁺_S(X) ⟶ restrict(ℭ[q])(St⁺_T(q_! X))` induced by
a simplicial map `q : S ⟶ T`. -/
def markedStraighteningPushforwardMap {S T : SSet.{u}} (q : S ⟶ T) (X : MarkedSSetOver S) :
    (coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))).obj X ⟶
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map q)).obj
        ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj T))).obj
          ((Over.map (MarkedSSet.sharp.map q)).obj X)) :=
  ((MarkedSimplicialPresheafDiagram.extendAdjunction (coherentRealization.map q)).homEquiv _ _)
    ((coherentMarkedStraighteningTargetChange (𝟙 _) (coherentRealization.map q)).inv.app X ≫
      (eqToIso (congrArg coherentMarkedStraighteningFunctor
        ((Category.id_comp (coherentRealization.map q)).trans
          (Category.comp_id (coherentRealization.map q)).symm))).hom.app X ≫
      (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app X)

private theorem markedStraighteningPushforwardMap_naturality {S T : SSet.{u}} (q : S ⟶ T)
    {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    (coherentMarkedStraighteningFunctor (𝟙 _)).map f ≫ markedStraighteningPushforwardMap q Y =
      markedStraighteningPushforwardMap q X ≫
        (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map q)).map
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map
            ((Over.map (MarkedSSet.sharp.map q)).map f)) := by
  let r := coherentRealization.map q
  let eqNat := eqToIso (congrArg coherentMarkedStraighteningFunctor
    ((Category.id_comp r).trans (Category.comp_id r).symm))
  unfold markedStraighteningPushforwardMap
  rw [← extendAdjunction_homEquiv_naturality_left r,
    ← extendAdjunction_homEquiv_naturality_right r]
  apply congrArg ((MarkedSimplicialPresheafDiagram.extendAdjunction r).homEquiv _ _)
  have h1 : (MarkedSimplicialPresheafDiagram.extend r).map
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map f) ≫
      (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app Y =
      (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app X ≫
        (coherentMarkedStraighteningFunctor (𝟙 _ ≫ r)).map f :=
    (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.naturality f
  have h2 := eqNat.hom.naturality f
  have h3 : (coherentMarkedStraighteningFunctor (r ≫ 𝟙 _)).map f ≫
      (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app Y =
      (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app X ≫
        (coherentMarkedStraighteningFunctor (𝟙 _)).map
          ((Over.map (MarkedSSet.sharp.map q)).map f) :=
    (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.naturality f
  calc (MarkedSimplicialPresheafDiagram.extend r).map ((coherentMarkedStraighteningFunctor (𝟙 _)).map f) ≫
        (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app Y ≫
        eqNat.hom.app Y ≫
        (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app Y
      = ((MarkedSimplicialPresheafDiagram.extend r).map ((coherentMarkedStraighteningFunctor (𝟙 _)).map f) ≫
          (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app Y) ≫
        (eqNat.hom.app Y ≫ (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app Y) := by
        simp only [Category.assoc]
    _ = ((coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app X ≫
          (coherentMarkedStraighteningFunctor (𝟙 _ ≫ r)).map f) ≫
        (eqNat.hom.app Y ≫ (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app Y) := by
        rw [h1]
    _ = (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app X ≫
        ((coherentMarkedStraighteningFunctor (𝟙 _ ≫ r)).map f ≫ eqNat.hom.app Y) ≫
        (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app Y := by
        simp only [Category.assoc]
    _ = (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app X ≫
        (eqNat.hom.app X ≫ (coherentMarkedStraighteningFunctor (r ≫ 𝟙 _)).map f) ≫
        (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app Y := by
        rw [h2]
    _ = (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app X ≫
        eqNat.hom.app X ≫
        ((coherentMarkedStraighteningFunctor (r ≫ 𝟙 _)).map f ≫
          (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app Y) := by
        simp only [Category.assoc]
    _ = _ := by
        rw [h3]
        simp only [Category.assoc]
        rfl

private theorem markedStraighteningPushforwardMap_component_hom {S T : SSet.{u}} (q : S ⟶ T)
    (X : MarkedSSetOver S) (x : coherentRealization.obj S) :
    SimplicialPresheafDiagram.component (markedStraighteningPushforwardMap q X).hom x =
      SimplicialPresheafDiagram.component (targetUnit (𝟙 _) (coherentRealization.map q) (Over.mk X.hom.hom)) x ≫
      SimplicialPresheafDiagram.component
        ((eqToIso (congrArg coherentStraighteningFunctor
          ((Category.id_comp (coherentRealization.map q)).trans
            (Category.comp_id (coherentRealization.map q)).symm))).hom.app (Over.mk X.hom.hom))
        ((coherentRealization.map q).obj x) ≫
      SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange q (𝟙 _)).inv.app (Over.mk X.hom.hom))
        ((coherentRealization.map q).obj x) := by
  let r := coherentRealization.map q
  let P : Over S := Over.mk X.hom.hom
  let a := (coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app X ≫
    (eqToIso (congrArg coherentMarkedStraighteningFunctor
      ((Category.id_comp r).trans (Category.comp_id r).symm))).hom.app X ≫
    (coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app X
  have h1 : (markedStraighteningPushforwardMap q X).hom =
      (SimplicialPresheafDiagram.extendAdjunction r).homEquiv _ _ a.hom :=
    extendAdjunction_homEquiv_hom r a
  rw [h1]
  have h2 : a.hom = targetComparison (𝟙 _) r P ≫
      ((eqToIso (congrArg coherentStraighteningFunctor
        ((Category.id_comp r).trans (Category.comp_id r).symm))).hom.app P ≫
      (coherentStraighteningSourceChange q (𝟙 _)).inv.app P) := by
    dsimp only [a]
    change ((coherentMarkedStraighteningTargetChange (𝟙 _) r).inv.app X).hom ≫
      ((eqToIso (congrArg coherentMarkedStraighteningFunctor
        ((Category.id_comp r).trans (Category.comp_id r).symm))).hom.app X).hom ≫
      ((coherentMarkedStraighteningSourceChange q (𝟙 _)).inv.app X).hom = _
    rw [markedTargetChange_inv_hom]
    have hEq : ((eqToIso (congrArg coherentMarkedStraighteningFunctor
        ((Category.id_comp r).trans (Category.comp_id r).symm))).hom.app X).hom =
      (eqToIso (congrArg coherentStraighteningFunctor
        ((Category.id_comp r).trans (Category.comp_id r).symm))).hom.app P := by
      have hgen : ∀ (f₁ f₂ : coherentRealization.obj S ⟶ coherentRealization.obj T) (hf : f₁ = f₂),
          ((eqToIso (congrArg coherentMarkedStraighteningFunctor hf)).hom.app X).hom =
          (eqToIso (congrArg coherentStraighteningFunctor hf)).hom.app P := by
        intro f₁ f₂ hf; subst hf; rfl
      exact hgen _ _ ((Category.id_comp r).trans (Category.comp_id r).symm)
    rw [hEq]
    rfl
  rw [h2, Adjunction.homEquiv_naturality_right]
  have htc : (SimplicialPresheafDiagram.extendAdjunction r).homEquiv
      ((coherentStraighteningFunctor (𝟙 _)).obj P)
      ((coherentStraighteningFunctor (𝟙 _ ≫ r)).obj P)
      (targetComparison (𝟙 _) r P) = targetUnit (𝟙 _) r P :=
    ((SimplicialPresheafDiagram.extendAdjunction r).homEquiv _ _).apply_symm_apply _
  change SimplicialPresheafDiagram.component
    ((SimplicialPresheafDiagram.extendAdjunction r).homEquiv
        ((coherentStraighteningFunctor (𝟙 _)).obj P)
        ((coherentStraighteningFunctor (𝟙 _ ≫ r)).obj P)
        (targetComparison (𝟙 _) r P) ≫
      (SimplicialPresheafDiagram.restrict r).map _) x = _
  rw [htc, SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.restrict_component,
    SimplicialPresheafDiagram.component_comp]

set_option maxHeartbeats 900000 in
/-- Compatibility of `markedStraighteningPushforwardMap q` with `markedStraighteningVertexIso`
and `extendConstantIso_restrict_naturality`: on a vertex-inclusion object `(markedVertexInclusion s).obj M`,
pushing forward along `q : S ⟶ T` identifies (up to isomorphisms) with
`freeMarkedDiagramRestrictMap (coherentRealization.map q) (vertexLabel (𝟙 _) s) (T M)`. -/
theorem markedStraighteningPushforwardMap_vertex_cartesianEquivalence
    {S T : SSet.{u}} (q : S ⟶ T) (s : (Δ[0] : SSet.{u}) ⟶ S) (M : MarkedSSet.{u})
    (x : coherentRealization.obj S)
    (hW1 : IsWeaklyContractible (x ⟶[SSet.{u}] vertexLabel (𝟙 (coherentRealization.obj S)) s))
    (hW2 : IsWeaklyContractible
      ((coherentRealization.map q).obj x ⟶[SSet.{u}]
        (coherentRealization.map q).obj (vertexLabel (𝟙 (coherentRealization.obj S)) s))) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (markedStraighteningPushforwardMap q ((markedVertexInclusion s).obj M)) x) := by
  let r := coherentRealization.map q
  let i₀ := coherentRealization.map s
  let s' := s ≫ q
  let i₁ := coherentRealization.map s'
  have hi : i₀ ≫ r = i₁ := (coherentRealization.map_comp s q).symm
  let N := markedPointStraighteningFunctor.obj M
  let X := (markedVertexInclusion s).obj M
  let X' := (Over.map (MarkedSSet.sharp.map q)).obj X
  let eX' : X' ≅ (markedVertexInclusion s').obj M :=
    Over.isoMk (Iso.refl M) (by
      change 𝟙 M ≫ MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map s' =
        (MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map s) ≫ MarkedSSet.sharp.map q
      rw [Category.id_comp, Category.assoc, ← MarkedSSet.sharp.map_comp])
  let e1 : (coherentMarkedStraighteningFunctor (𝟙 _)).obj X ≅
      (markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend i₀).obj N :=
    (markedStraighteningVertexIso (𝟙 _) s).app M ≪≫
      eqToIso (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.extend k).obj
        (markedPointConstantFunctor.obj N)) (Category.comp_id i₀))
  let e2 : (coherentMarkedStraighteningFunctor (𝟙 _)).obj X' ≅
      (markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend (i₀ ≫ r)).obj N :=
    (coherentMarkedStraighteningFunctor (𝟙 _)).mapIso eX' ≪≫
      (markedStraighteningVertexIso (𝟙 _) s').app M ≪≫
      eqToIso (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.extend k).obj
        (markedPointConstantFunctor.obj N)) ((Category.comp_id i₁).trans hi.symm))
  let adj_i := MarkedSimplicialPresheafDiagram.extendAdjunction i₀
  let adj_ir := MarkedSimplicialPresheafDiagram.extendAdjunction (i₀ ≫ r)
  let η_comp : (markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend i₀).obj N ⟶
      (MarkedSimplicialPresheafDiagram.restrict r).obj
        ((markedPointConstantFunctor ⋙ MarkedSimplicialPresheafDiagram.extend (i₀ ≫ r)).obj N) :=
    (adj_i.homEquiv _ _).symm
      (adj_ir.unit.app (markedPointConstantFunctor.obj N) ≫ (restrictCompIso i₀ r _).hom)
  -- Check that `e1.inv ≫ markedStraighteningPushforwardMap q X ≫ (restrict r).map e2.hom = η_comp`
  have hMain : e1.inv ≫ markedStraighteningPushforwardMap q X ≫
      (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom = η_comp := by
    apply (adj_i.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro b
    have hb := pointObject_unique b
    subst b
    -- Both sides are maps `const(T M)(b₀) ⟶ ((extend (i₀ ≫ r))(const(T M)))(r(i₀(b₀)))`
    -- Check via `targetUnit` and `coherentRelativeConeSourceChange` on `P₀ = overPointFunctor.obj M`
    let P₀ : Over (straighteningBasePoint : SSet.{u}) :=
      Over.mk (MarkedSSet.overPointFunctor.obj M).hom.hom
    let F₀ := (coherentMarkedStraighteningFunctor straighteningPointIdentity).obj
      (MarkedSSet.overPointFunctor.obj M)
    let e_pt : F₀ ≅ markedPointConstantFunctor.obj N :=
      pointEvaluationEquivalence.{u}.unitIso.app F₀ ≪≫
        markedPointConstantFunctor.mapIso (pointStraighteningIso.app M)
    have h_e1 : e1.inv =
        (MarkedSimplicialPresheafDiagram.extend i₀).map e_pt.inv ≫
        (coherentMarkedStraighteningTargetChange (𝟙 _) i₀).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
        (eqToIso (congrArg coherentMarkedStraighteningFunctor
          ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app
          (MarkedSSet.overPointFunctor.obj M) ≫
        (coherentMarkedStraighteningSourceChange s (𝟙 _)).inv.app (MarkedSSet.overPointFunctor.obj M) := by
      have h_mv : (markedStraighteningVertexIso (𝟙 _) s).inv.app M =
          (MarkedSimplicialPresheafDiagram.extend (i₀ ≫ 𝟙 _)).map e_pt.inv ≫
          (coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ 𝟙 _)).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
          eqToHom (congrArg (fun f ↦ (coherentMarkedStraighteningFunctor f).obj
            (MarkedSSet.overPointFunctor.obj M)) (Category.id_comp (i₀ ≫ 𝟙 _))) ≫
          (coherentMarkedStraighteningSourceChange s (𝟙 _)).inv.app (MarkedSSet.overPointFunctor.obj M) := by
        apply MarkedSimplicialPresheafDiagram.Hom.ext
        dsimp only [markedStraighteningVertexIso, e_pt]
        simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
          Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, (MarkedSimplicialPresheafDiagram.extend _).map_comp,
          Category.id_comp, Category.comp_id, Category.assoc]
        rfl
      have hgen : ∀ (k : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ coherentRealization.obj S)
          (hk : k = i₀),
          eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.extend j).obj
              (markedPointConstantFunctor.obj N)) hk.symm) ≫
            (MarkedSimplicialPresheafDiagram.extend k).map e_pt.inv ≫
            (coherentMarkedStraighteningTargetChange (𝟙 _) k).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            eqToHom (congrArg (fun f ↦ (coherentMarkedStraighteningFunctor f).obj
              (MarkedSSet.overPointFunctor.obj M)) (Category.id_comp k)) =
          (MarkedSimplicialPresheafDiagram.extend i₀).map e_pt.inv ≫
            (coherentMarkedStraighteningTargetChange (𝟙 _) i₀).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            eqToHom (congrArg (fun f ↦ (coherentMarkedStraighteningFunctor f).obj
              (MarkedSSet.overPointFunctor.obj M)) ((Category.id_comp i₀).trans hk.symm)) := by
        intro k hk; subst hk; simp
      have h0 := hgen (i₀ ≫ 𝟙 _) (Category.comp_id i₀)
      change eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.extend j).obj
          (markedPointConstantFunctor.obj N)) (Category.comp_id i₀).symm) ≫
        (markedStraighteningVertexIso (𝟙 _) s).inv.app M = _
      rw [h_mv]
      have h0' := congrArg (· ≫ (coherentMarkedStraighteningSourceChange s (𝟙 _)).inv.app
        (MarkedSSet.overPointFunctor.obj M)) h0
      have heq_app : (eqToIso (congrArg coherentMarkedStraighteningFunctor
          ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app
          (MarkedSSet.overPointFunctor.obj M) =
        eqToHom (congrArg (fun f ↦ (coherentMarkedStraighteningFunctor f).obj
          (MarkedSSet.overPointFunctor.obj M))
          ((Category.id_comp i₀).trans (Category.comp_id i₀).symm)) := by
        have hgen2 : ∀ (f₁ f₂ : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ coherentRealization.obj S)
            (hf : f₁ = f₂),
            (eqToIso (congrArg coherentMarkedStraighteningFunctor hf)).hom.app
              (MarkedSSet.overPointFunctor.obj M) =
            eqToHom (congrArg (fun f ↦ (coherentMarkedStraighteningFunctor f).obj
              (MarkedSSet.overPointFunctor.obj M)) hf) := by
          intro f₁ f₂ hf; subst hf; rfl
        exact hgen2 _ _ ((Category.id_comp i₀).trans (Category.comp_id i₀).symm)
      rw [heq_app]
      simpa only [Category.assoc] using h0'
    -- Use `adj_i.homEquiv` directly on the unmarked `SimplicialPresheafDiagram`!
    let d_i := SimplicialPresheafDiagram.extendAdjunction i₀
    let d_ir := SimplicialPresheafDiagram.extendAdjunction (i₀ ≫ r)
    have hL : SimplicialPresheafDiagram.component
        ((adj_i.homEquiv _ _) (e1.inv ≫ markedStraighteningPushforwardMap q X ≫
          (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom)).hom straighteningPointObject =
      SimplicialPresheafDiagram.component e_pt.inv.hom straighteningPointObject ≫
      SimplicialPresheafDiagram.component (targetUnit (𝟙 _) i₀ P₀) straighteningPointObject ≫
      SimplicialPresheafDiagram.component
        ((eqToIso (congrArg coherentStraighteningFunctor
          ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app P₀) (i₀.obj straighteningPointObject) ≫
      SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange s (𝟙 _)).inv.app P₀) (i₀.obj straighteningPointObject) ≫
      SimplicialPresheafDiagram.component (markedStraighteningPushforwardMap q X).hom (i₀.obj straighteningPointObject) ≫
      SimplicialPresheafDiagram.component e2.hom.hom (r.obj (i₀.obj straighteningPointObject)) := by
      have h1 : ((adj_i.homEquiv _ _) (e1.inv ≫ markedStraighteningPushforwardMap q X ≫
            (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom)).hom =
          e_pt.inv.hom ≫ (d_i.homEquiv _ _)
            (((coherentMarkedStraighteningTargetChange (𝟙 _) i₀).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            (eqToIso (congrArg coherentMarkedStraighteningFunctor
              ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app
              (MarkedSSet.overPointFunctor.obj M) ≫
            (coherentMarkedStraighteningSourceChange s (𝟙 _)).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            markedStraighteningPushforwardMap q X ≫
            (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom).hom) := by
        rw [h_e1]
        have hcomp : ((MarkedSimplicialPresheafDiagram.extend i₀).map e_pt.inv ≫
            (coherentMarkedStraighteningTargetChange (𝟙 _) i₀).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            (eqToIso (congrArg coherentMarkedStraighteningFunctor
              ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app
              (MarkedSSet.overPointFunctor.obj M) ≫
            (coherentMarkedStraighteningSourceChange s (𝟙 _)).inv.app (MarkedSSet.overPointFunctor.obj M)) ≫
            markedStraighteningPushforwardMap q X ≫
            (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom =
          (MarkedSimplicialPresheafDiagram.extend i₀).map e_pt.inv ≫
            ((coherentMarkedStraighteningTargetChange (𝟙 _) i₀).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            (eqToIso (congrArg coherentMarkedStraighteningFunctor
              ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app
              (MarkedSSet.overPointFunctor.obj M) ≫
            (coherentMarkedStraighteningSourceChange s (𝟙 _)).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            markedStraighteningPushforwardMap q X ≫
            (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom) := by
          simp only [Category.assoc]
        rw [hcomp, extendAdjunction_homEquiv_naturality_left i₀,
          markedDiagram_comp_hom, extendAdjunction_homEquiv_hom i₀]
      rw [h1, SimplicialPresheafDiagram.component_comp]
      apply congrArg (SimplicialPresheafDiagram.component e_pt.inv.hom straighteningPointObject ≫ ·)
      have hbody : ((coherentMarkedStraighteningTargetChange (𝟙 _) i₀).inv.app
              (MarkedSSet.overPointFunctor.obj M) ≫
            (eqToIso (congrArg coherentMarkedStraighteningFunctor
              ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app
              (MarkedSSet.overPointFunctor.obj M) ≫
            (coherentMarkedStraighteningSourceChange s (𝟙 _)).inv.app (MarkedSSet.overPointFunctor.obj M) ≫
            markedStraighteningPushforwardMap q X ≫
            (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom).hom =
          targetComparison (𝟙 _) i₀ P₀ ≫
            ((eqToIso (congrArg coherentStraighteningFunctor
              ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app P₀ ≫
            (coherentStraighteningSourceChange s (𝟙 _)).inv.app P₀ ≫
            (markedStraighteningPushforwardMap q X).hom ≫
            (SimplicialPresheafDiagram.restrict r).map e2.hom.hom) := by
        change ((coherentMarkedStraighteningTargetChange (𝟙 _) i₀).inv.app _).hom ≫
          ((eqToIso (congrArg coherentMarkedStraighteningFunctor
            ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app _).hom ≫ _ = _
        rw [markedTargetChange_inv_hom]
        have hEq : ((eqToIso (congrArg coherentMarkedStraighteningFunctor
            ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app
              (MarkedSSet.overPointFunctor.obj M)).hom =
          (eqToIso (congrArg coherentStraighteningFunctor
            ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app P₀ := by
          have hgen3 : ∀ (f₁ f₂ : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ coherentRealization.obj S)
              (hf : f₁ = f₂),
              ((eqToIso (congrArg coherentMarkedStraighteningFunctor hf)).hom.app
                (MarkedSSet.overPointFunctor.obj M)).hom =
              (eqToIso (congrArg coherentStraighteningFunctor hf)).hom.app P₀ := by
            intro f₁ f₂ hf; subst hf; rfl
          exact hgen3 _ _ ((Category.id_comp i₀).trans (Category.comp_id i₀).symm)
        rw [hEq]
        rfl
      rw [hbody, Adjunction.homEquiv_naturality_right]
      have htc : (d_i.homEquiv F₀.diagram _) (targetComparison (𝟙 _) i₀ P₀) = targetUnit (𝟙 _) i₀ P₀ :=
        (d_i.homEquiv _ _).apply_symm_apply _
      rw [htc]
      simp only [SimplicialPresheafDiagram.component_comp,
        SimplicialPresheafDiagram.restrict_component]
    have hR : SimplicialPresheafDiagram.component
        (adj_ir.unit.app (markedPointConstantFunctor.obj N) ≫ (restrictCompIso i₀ r _).hom).hom
        straighteningPointObject =
      SimplicialPresheafDiagram.component e_pt.inv.hom straighteningPointObject ≫
      SimplicialPresheafDiagram.component (targetUnit (𝟙 _) (i₀ ≫ r) P₀) straighteningPointObject ≫
      SimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app
          (MarkedSSet.overPointFunctor.obj M)).hom (r.obj (i₀.obj straighteningPointObject)) ≫
      SimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.extend (i₀ ≫ r)).map e_pt.hom).hom
        (r.obj (i₀.obj straighteningPointObject)) := by
      rw [comp_restrictCompIso_component_hom,
        extendAdjunction_unit_hom (i₀ ≫ r) (markedPointConstantFunctor.obj N)]
      have hnatU := congrArg (fun k ↦ SimplicialPresheafDiagram.component k straighteningPointObject)
        (d_ir.unit.naturality e_pt.hom.hom)
      have hunit_tc : SimplicialPresheafDiagram.component (d_ir.unit.app F₀.diagram)
          straighteningPointObject =
        SimplicialPresheafDiagram.component (targetUnit (𝟙 _) (i₀ ≫ r) P₀) straighteningPointObject ≫
        SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app
            (MarkedSSet.overPointFunctor.obj M)).hom (r.obj (i₀.obj straighteningPointObject)) := by
        have h1 : (d_ir.homEquiv _ _) (targetComparison (𝟙 _) (i₀ ≫ r) P₀ ≫
            ((coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app
              (MarkedSSet.overPointFunctor.obj M)).hom) = d_ir.unit.app F₀.diagram := by
          have hinv : targetComparison (𝟙 _) (i₀ ≫ r) P₀ ≫
              ((coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app
                (MarkedSSet.overPointFunctor.obj M)).hom = 𝟙 _ := by
            rw [← markedTargetChange_inv_hom (𝟙 _) (i₀ ≫ r) (MarkedSSet.overPointFunctor.obj M)]
            exact congrArg MarkedSimplicialPresheafDiagram.Hom.hom
              ((coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).inv_hom_id_app
                (MarkedSSet.overPointFunctor.obj M))
          rw [hinv]
          exact Adjunction.homEquiv_id d_ir F₀.diagram
        rw [Adjunction.homEquiv_naturality_right] at h1
        have htc : (d_ir.homEquiv _ _) (targetComparison (𝟙 _) (i₀ ≫ r) P₀) =
            targetUnit (𝟙 _) (i₀ ≫ r) P₀ :=
          (d_ir.homEquiv _ _).apply_symm_apply _
        rw [htc] at h1
        have hc := congrArg (fun k ↦ SimplicialPresheafDiagram.component k straighteningPointObject) h1.symm
        rw [SimplicialPresheafDiagram.component_comp,
          SimplicialPresheafDiagram.restrict_component] at hc
        exact hc
      have hcancel : SimplicialPresheafDiagram.component e_pt.inv.hom straighteningPointObject ≫
          SimplicialPresheafDiagram.component e_pt.hom.hom straighteningPointObject = 𝟙 _ := by
        rw [← SimplicialPresheafDiagram.component_comp, ← markedDiagram_comp_hom, e_pt.inv_hom_id]
        exact SimplicialPresheafDiagram.component_id _ _
      calc SimplicialPresheafDiagram.component (d_ir.unit.app _ ) straighteningPointObject
          = (SimplicialPresheafDiagram.component e_pt.inv.hom straighteningPointObject ≫
              SimplicialPresheafDiagram.component e_pt.hom.hom straighteningPointObject) ≫
            SimplicialPresheafDiagram.component (d_ir.unit.app _) straighteningPointObject := by
            rw [hcancel, Category.id_comp]
        _ = SimplicialPresheafDiagram.component e_pt.inv.hom straighteningPointObject ≫
            (SimplicialPresheafDiagram.component e_pt.hom.hom straighteningPointObject ≫
              SimplicialPresheafDiagram.component (d_ir.unit.app _) straighteningPointObject) :=
            Category.assoc _ _ _
        _ = _ := by
            rw [← SimplicialPresheafDiagram.component_comp]
            change _ ≫ SimplicialPresheafDiagram.component
              (e_pt.hom.hom ≫ d_ir.unit.app (markedPointConstantFunctor.obj N).diagram) _ = _
            change SimplicialPresheafDiagram.component
                (e_pt.hom.hom ≫ d_ir.unit.app (markedPointConstantFunctor.obj N).diagram) _ = _ at hnatU
            rw [hnatU, SimplicialPresheafDiagram.component_comp, Functor.comp_map,
              SimplicialPresheafDiagram.restrict_component, hunit_tc, Category.assoc]
            rfl
    change SimplicialPresheafDiagram.component
        ((adj_i.homEquiv _ _) (e1.inv ≫ markedStraighteningPushforwardMap q X ≫
          (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom)).hom straighteningPointObject =
      SimplicialPresheafDiagram.component
        (adj_ir.unit.app (markedPointConstantFunctor.obj N) ≫ (restrictCompIso i₀ r _).hom).hom
        straighteningPointObject
    rw [hL, hR]
    apply congrArg (SimplicialPresheafDiagram.component e_pt.inv.hom straighteningPointObject ≫ ·)
    -- Express `e2.hom` in terms of `eX'`, `SourceChange`, `eqToIso`, `TargetChange`, `extend e_pt.hom`
    have h_e2 : e2.hom =
        (coherentMarkedStraighteningFunctor (𝟙 _)).map eX'.hom ≫
        (coherentMarkedStraighteningSourceChange s' (𝟙 _)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
        (eqToIso (congrArg coherentMarkedStraighteningFunctor
          ((Category.comp_id i₁).trans (hi.symm.trans (Category.id_comp (i₀ ≫ r)).symm)))).hom.app
          (MarkedSSet.overPointFunctor.obj M) ≫
        (coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
        (MarkedSimplicialPresheafDiagram.extend (i₀ ≫ r)).map e_pt.hom := by
      have h_mv2 : (markedStraighteningVertexIso (𝟙 _) s').hom.app M =
          (coherentMarkedStraighteningSourceChange s' (𝟙 _)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
          (eqToIso (congrArg coherentMarkedStraighteningFunctor
            (Category.id_comp (i₁ ≫ 𝟙 _)).symm)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
          (coherentMarkedStraighteningTargetChange (𝟙 _) (i₁ ≫ 𝟙 _)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
          (MarkedSimplicialPresheafDiagram.extend (i₁ ≫ 𝟙 _)).map e_pt.hom := by
        dsimp only [markedStraighteningVertexIso, e_pt]
        simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
          Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Functor.associator_inv_app,
          (MarkedSimplicialPresheafDiagram.extend _).map_comp,
          Category.id_comp, Category.comp_id, Category.assoc]
        exact Category.id_comp _
      have hgen2 : ∀ (k : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ coherentRealization.obj T)
          (hk : k = i₀ ≫ r),
          (eqToIso (congrArg coherentMarkedStraighteningFunctor
              (Category.id_comp k).symm)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
            (coherentMarkedStraighteningTargetChange (𝟙 _) k).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
            (MarkedSimplicialPresheafDiagram.extend k).map e_pt.hom ≫
            eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.extend j).obj
              (markedPointConstantFunctor.obj N)) hk) =
          (eqToIso (congrArg coherentMarkedStraighteningFunctor
              (hk.trans (Category.id_comp (i₀ ≫ r)).symm))).hom.app
              (MarkedSSet.overPointFunctor.obj M) ≫
            (coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫
            (MarkedSimplicialPresheafDiagram.extend (i₀ ≫ r)).map e_pt.hom := by
        intro k hk; subst hk
        simp
      have h0 := hgen2 (i₁ ≫ 𝟙 _) ((Category.comp_id i₁).trans hi.symm)
      change (coherentMarkedStraighteningFunctor (𝟙 _)).map eX'.hom ≫
        (markedStraighteningVertexIso (𝟙 _) s').hom.app M ≫
        eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.extend j).obj
          (markedPointConstantFunctor.obj N)) ((Category.comp_id i₁).trans hi.symm)) = _
      rw [h_mv2]
      simpa only [Category.assoc] using congrArg
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map eX'.hom ≫
          (coherentMarkedStraighteningSourceChange s' (𝟙 _)).hom.app (MarkedSSet.overPointFunctor.obj M) ≫ ·) h0
    have he2 : SimplicialPresheafDiagram.component e2.hom.hom (r.obj (i₀.obj straighteningPointObject)) =
        SimplicialPresheafDiagram.component
          ((coherentStraighteningFunctor (𝟙 _)).map ((Over.post MarkedSSet.forget).map eX'.hom))
          (r.obj (i₀.obj straighteningPointObject)) ≫
        SimplicialPresheafDiagram.component ((coherentStraighteningSourceChange s' (𝟙 _)).hom.app P₀)
          (r.obj (i₀.obj straighteningPointObject)) ≫
        SimplicialPresheafDiagram.component
          ((eqToIso (congrArg coherentStraighteningFunctor
            ((Category.comp_id i₁).trans (hi.symm.trans (Category.id_comp (i₀ ≫ r)).symm)))).hom.app P₀)
          (r.obj (i₀.obj straighteningPointObject)) ≫
        SimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app
            (MarkedSSet.overPointFunctor.obj M)).hom (r.obj (i₀.obj straighteningPointObject)) ≫
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.extend (i₀ ≫ r)).map e_pt.hom).hom
          (r.obj (i₀.obj straighteningPointObject)) := by
      have hEq : ((eqToIso (congrArg coherentMarkedStraighteningFunctor
          ((Category.comp_id i₁).trans (hi.symm.trans (Category.id_comp (i₀ ≫ r)).symm)))).hom.app
            (MarkedSSet.overPointFunctor.obj M)).hom =
        (eqToIso (congrArg coherentStraighteningFunctor
          ((Category.comp_id i₁).trans (hi.symm.trans (Category.id_comp (i₀ ≫ r)).symm)))).hom.app P₀ := by
        have hgen4 : ∀ (f₁ f₂ : coherentRealization.obj (straighteningBasePoint : SSet.{u}) ⟶ coherentRealization.obj T)
            (hf : f₁ = f₂),
            ((eqToIso (congrArg coherentMarkedStraighteningFunctor hf)).hom.app
              (MarkedSSet.overPointFunctor.obj M)).hom =
            (eqToIso (congrArg coherentStraighteningFunctor hf)).hom.app P₀ := by
          intro f₁ f₂ hf; subst hf; rfl
        exact hgen4 _ _ ((Category.comp_id i₁).trans (hi.symm.trans (Category.id_comp (i₀ ≫ r)).symm))
      rw [h_e2]
      simp only [markedDiagram_comp_hom, SimplicialPresheafDiagram.component_comp]
      rw [hEq]
      rfl
    rw [he2, markedStraighteningPushforwardMap_component_hom]
    simp only [← Category.assoc]
    apply congrArg (· ≫ SimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.extend (i₀ ≫ r)).map e_pt.hom).hom
      (r.obj (i₀.obj straighteningPointObject)))
    apply congrArg (· ≫ SimplicialPresheafDiagram.component
      ((coherentMarkedStraighteningTargetChange (𝟙 _) (i₀ ≫ r)).hom.app
        (MarkedSSet.overPointFunctor.obj M)).hom
      (r.obj (i₀.obj straighteningPointObject)))
    -- Now purely an equality of `homMap`s of relative cones on `P₀`!
    -- Show the underlying relative-cone functor `coherentRelativeCone P₀.hom (𝟙 _) ⟶ coherentRelativeCone P₀.hom (𝟙 _ ≫ (i₀ ≫ r))`
    -- is equal on both sides by `pushout.hom_ext`!
    let c₀ := coneTargetMap (𝟙 _) i₀ P₀.hom
    let hl1 : coherentRealization.map P₀.hom ≫ (𝟙 _ ≫ i₀) =
        coherentRealization.map P₀.hom ≫ (coherentRealization.map s ≫ 𝟙 _) := by
      dsimp only [i₀]; simp
    let c₁ : coherentRelativeCone P₀.hom (𝟙 _ ≫ i₀) ⟶
        coherentRelativeCone P₀.hom (coherentRealization.map s ≫ 𝟙 _) :=
      (isoFromLeg hl1).hom
    let c₂ := (coherentRelativeConeSourceChange s (𝟙 _) P₀.hom).inv
    let c₃ := coneTargetMap (𝟙 _) r (P₀.hom ≫ s)
    let hl4 : coherentRealization.map (P₀.hom ≫ s) ≫ (𝟙 _ ≫ r) =
        coherentRealization.map (P₀.hom ≫ s) ≫ (coherentRealization.map q ≫ 𝟙 _) := by
      dsimp only [r]; simp
    let c₄ : coherentRelativeCone (P₀.hom ≫ s) (𝟙 _ ≫ r) ⟶
        coherentRelativeCone (P₀.hom ≫ s) (coherentRealization.map q ≫ 𝟙 _) :=
      (isoFromLeg hl4).hom
    let c₅ := (coherentRelativeConeSourceChange q (𝟙 _) (P₀.hom ≫ s)).inv
    let c₆ := coherentRelativeConeMap (p := (P₀.hom ≫ s) ≫ q) (q := P₀.hom ≫ s') (𝟙 P₀.left)
      (by dsimp only [s']; rw [Category.id_comp, Category.assoc]) (𝟙 _)
    let c₇ := (coherentRelativeConeSourceChange s' (𝟙 _) P₀.hom).hom
    let hl8 : coherentRealization.map P₀.hom ≫ (coherentRealization.map s' ≫ 𝟙 _) =
        coherentRealization.map P₀.hom ≫ (𝟙 _ ≫ (i₀ ≫ r)) := by
      change coherentRealization.map P₀.hom ≫ (i₁ ≫ 𝟙 _) = _
      rw [Category.comp_id, hi, Category.id_comp]
    let c₈ : coherentRelativeCone P₀.hom (coherentRealization.map s' ≫ 𝟙 _) ⟶
        coherentRelativeCone P₀.hom (𝟙 _ ≫ (i₀ ≫ r)) :=
      (isoFromLeg hl8).hom
    have hf2 : coneFree P₀.hom (i₀ ≫ 𝟙 _) ≫ c₂ = coneFree (P₀.hom ≫ s) (𝟙 _) := by
      have := congrArg (· ≫ c₂) (coherentRelativeConeSourceChange_inl s (𝟙 _) P₀.hom)
      simpa only [c₂, Category.assoc, Iso.hom_inv_id, Category.comp_id] using this.symm
    have hf5 : coneFree (P₀.hom ≫ s) (r ≫ 𝟙 _) ≫ c₅ = coneFree ((P₀.hom ≫ s) ≫ q) (𝟙 _) := by
      have := congrArg (· ≫ c₅) (coherentRelativeConeSourceChange_inl q (𝟙 _) (P₀.hom ≫ s))
      simpa only [c₅, Category.assoc, Iso.hom_inv_id, Category.comp_id] using this.symm
    have hf6 : coneFree ((P₀.hom ≫ s) ≫ q) (𝟙 _) ≫ c₆ = coneFree (P₀.hom ≫ s') (𝟙 _) := by
      have h := coherentRelativeConeMap_coneLeg (p := (P₀.hom ≫ s) ≫ q) (q := P₀.hom ≫ s')
        (𝟙 P₀.left) (by dsimp only [s']; rw [Category.id_comp, Category.assoc]) (𝟙 _)
      have hid : Prod.mkHom (𝟙 P₀.left) (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := rfl
      exact h.trans (by
        rw [hid, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp])
    have hb2 : coherentRelativeConeBase P₀.hom (i₀ ≫ 𝟙 _) ≫ c₂ =
        coherentRelativeConeBase (P₀.hom ≫ s) (𝟙 _) := by
      have := congrArg (· ≫ c₂) (coherentRelativeConeSourceChange_base s (𝟙 _) P₀.hom)
      simpa only [c₂, Category.assoc, Iso.hom_inv_id, Category.comp_id] using this.symm
    have hb5 : coherentRelativeConeBase (P₀.hom ≫ s) (r ≫ 𝟙 _) ≫ c₅ =
        coherentRelativeConeBase ((P₀.hom ≫ s) ≫ q) (𝟙 _) := by
      have := congrArg (· ≫ c₅) (coherentRelativeConeSourceChange_base q (𝟙 _) (P₀.hom ≫ s))
      simpa only [c₅, Category.assoc, Iso.hom_inv_id, Category.comp_id] using this.symm
    have hb6 : coherentRelativeConeBase ((P₀.hom ≫ s) ≫ q) (𝟙 _) ≫ c₆ =
        coherentRelativeConeBase (P₀.hom ≫ s') (𝟙 _) :=
      coherentRelativeConeMap_base (p := (P₀.hom ≫ s) ≫ q) (q := P₀.hom ≫ s')
        (𝟙 P₀.left) (by dsimp only [s']; rw [Category.id_comp, Category.assoc]) (𝟙 _)
    have hcone : c₀ ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ =
        coneTargetMap (𝟙 _) (i₀ ≫ r) P₀.hom := by
      apply pushout.hom_ext
      · calc coneFree P₀.hom (𝟙 _) ≫ c₀ ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈
            = (coneFree P₀.hom (𝟙 _) ≫ c₀) ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ :=
              (Category.assoc _ _ _).symm
          _ = (coneFree P₀.hom (𝟙 _ ≫ i₀) ≫ c₁) ≫ c₂ ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [coneTargetMap_free]; exact (Category.assoc _ _ _).symm
          _ = (coneFree P₀.hom (i₀ ≫ 𝟙 _) ≫ c₂) ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [isoFromLeg_inl]; exact (Category.assoc _ _ _).symm
          _ = (coneFree (P₀.hom ≫ s) (𝟙 _) ≫ c₃) ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [hf2]; exact (Category.assoc _ _ _).symm
          _ = (coneFree (P₀.hom ≫ s) (𝟙 _ ≫ r) ≫ c₄) ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [coneTargetMap_free]; exact (Category.assoc _ _ _).symm
          _ = (coneFree (P₀.hom ≫ s) (r ≫ 𝟙 _) ≫ c₅) ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [isoFromLeg_inl]; exact (Category.assoc _ _ _).symm
          _ = (coneFree ((P₀.hom ≫ s) ≫ q) (𝟙 _) ≫ c₆) ≫ c₇ ≫ c₈ := by
              rw [hf5]; exact (Category.assoc _ _ _).symm
          _ = (coneFree (P₀.hom ≫ s') (𝟙 _) ≫ c₇) ≫ c₈ := by
              rw [hf6]; exact (Category.assoc _ _ _).symm
          _ = coneFree P₀.hom (i₁ ≫ 𝟙 _) ≫ c₈ := by
              rw [coherentRelativeConeSourceChange_inl]
          _ = coneFree P₀.hom (𝟙 _ ≫ (i₀ ≫ r)) := isoFromLeg_inl _
          _ = coneFree P₀.hom (𝟙 _) ≫ coneTargetMap (𝟙 _) (i₀ ≫ r) P₀.hom :=
              (coneTargetMap_free _ _ _).symm
      · calc coherentRelativeConeBase P₀.hom (𝟙 _) ≫ c₀ ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈
            = (coherentRelativeConeBase P₀.hom (𝟙 _) ≫ c₀) ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ :=
              (Category.assoc _ _ _).symm
          _ = i₀ ≫ (coherentRelativeConeBase P₀.hom (𝟙 _ ≫ i₀) ≫ c₁) ≫ c₂ ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [coneTargetMap_base, Category.assoc]; exact congrArg (i₀ ≫ ·) (Category.assoc _ _ _).symm
          _ = i₀ ≫ (coherentRelativeConeBase P₀.hom (i₀ ≫ 𝟙 _) ≫ c₂) ≫ c₃ ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [isoFromLeg_inr]; exact congrArg (i₀ ≫ ·) (Category.assoc _ _ _).symm
          _ = i₀ ≫ (coherentRelativeConeBase (P₀.hom ≫ s) (𝟙 _) ≫ c₃) ≫ c₄ ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [hb2]; exact congrArg (i₀ ≫ ·) (Category.assoc _ _ _).symm
          _ = i₀ ≫ r ≫ (coherentRelativeConeBase (P₀.hom ≫ s) (𝟙 _ ≫ r) ≫ c₄) ≫ c₅ ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [coneTargetMap_base, Category.assoc]
              exact congrArg (i₀ ≫ ·) (congrArg (r ≫ ·) (Category.assoc _ _ _).symm)
          _ = i₀ ≫ r ≫ (coherentRelativeConeBase (P₀.hom ≫ s) (r ≫ 𝟙 _) ≫ c₅) ≫ c₆ ≫ c₇ ≫ c₈ := by
              rw [isoFromLeg_inr]
              exact congrArg (i₀ ≫ ·) (congrArg (r ≫ ·) (Category.assoc _ _ _).symm)
          _ = i₀ ≫ r ≫ (coherentRelativeConeBase ((P₀.hom ≫ s) ≫ q) (𝟙 _) ≫ c₆) ≫ c₇ ≫ c₈ := by
              rw [hb5]
              exact congrArg (i₀ ≫ ·) (congrArg (r ≫ ·) (Category.assoc _ _ _).symm)
          _ = i₀ ≫ r ≫ (coherentRelativeConeBase (P₀.hom ≫ s') (𝟙 _) ≫ c₇) ≫ c₈ := by
              rw [hb6]
              exact congrArg (i₀ ≫ ·) (congrArg (r ≫ ·) (Category.assoc _ _ _).symm)
          _ = i₀ ≫ r ≫ coherentRelativeConeBase P₀.hom (i₁ ≫ 𝟙 _) ≫ c₈ := by
              rw [coherentRelativeConeSourceChange_base]
          _ = (i₀ ≫ r) ≫ coherentRelativeConeBase P₀.hom (𝟙 _ ≫ (i₀ ≫ r)) := by
              rw [isoFromLeg_inr, Category.assoc]
          _ = coherentRelativeConeBase P₀.hom (𝟙 _) ≫ coneTargetMap (𝟙 _) (i₀ ≫ r) P₀.hom :=
              (coneTargetMap_base _ _ _).symm
    -- Translate each factor to `homMap` and combine via `homMap_comp9`!
    have heqToIso_comp : ∀ {U : SSet.{u}} {B : SmallSimplicialCategory.{u}}
        {f₁ f₂ : coherentRealization.obj U ⟶ B} (hf : f₁ = f₂)
        (P : Over U) (y : B)
        (hl : coherentRealization.map P.hom ≫ f₁ = coherentRealization.map P.hom ≫ f₂),
        SimplicialPresheafDiagram.component
          ((eqToIso (congrArg coherentStraighteningFunctor hf)).hom.app P) y =
        homMap ((isoFromLeg hl).hom : coherentRelativeCone P.hom f₁ ⟶ coherentRelativeCone P.hom f₂)
          (congrArg (fun k ↦ k.obj y) (isoFromLeg_inr hl))
          (congrArg (fun k ↦ k.obj (coherentConeVertex P.left)) (isoFromLeg_inl hl)) := by
      intro U B f₁ f₂ hf P y hl
      subst hf
      change SimplicialPresheafDiagram.component (𝟙 _) y = _
      rw [SimplicialPresheafDiagram.component_id]
      change 𝟙 _ = homMap (EnrichedFunctor.id SSet.{u} _) rfl rfl
      rfl
    have hc0 : SimplicialPresheafDiagram.component
        (targetUnit (𝟙 _) i₀ P₀) straighteningPointObject =
        homMap c₀
          (congrArg (fun k ↦ k.obj straighteningPointObject) (coneTargetMap_base (𝟙 _) i₀ P₀.hom))
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) (coneTargetMap_free (𝟙 _) i₀ P₀.hom)) :=
      targetUnit_component (𝟙 _) i₀ P₀ straighteningPointObject
    have hc1 : SimplicialPresheafDiagram.component
        ((eqToIso (congrArg coherentStraighteningFunctor
          ((Category.id_comp i₀).trans (Category.comp_id i₀).symm))).hom.app P₀)
        (i₀.obj straighteningPointObject) =
        homMap c₁
          (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject)) (isoFromLeg_inr hl1))
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) (isoFromLeg_inl hl1)) :=
      heqToIso_comp ((Category.id_comp i₀).trans (Category.comp_id i₀).symm) P₀
        (i₀.obj straighteningPointObject) hl1
    have hc2 : SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange s (𝟙 _)).inv.app P₀)
        (i₀.obj straighteningPointObject) =
        homMap c₂
          (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject)) hb2)
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf2) := by
      have hinv := (coherentStraighteningSourceChange s (𝟙 _)).hom_inv_id_app P₀
      have hcmp := congrArg (fun k ↦ SimplicialPresheafDiagram.component k (i₀.obj straighteningPointObject)) hinv
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id,
        coherentStraighteningSourceChange_hom_component] at hcmp
      have hinv_l : homMap c₂
            (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject)) hb2)
            (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf2) ≫
          homMap (coherentRelativeConeSourceChange s (𝟙 _) P₀.hom).hom
            (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject))
              (coherentRelativeConeSourceChange_base s (𝟙 _) P₀.hom))
            (coherentRelativeConeSourceChange_apex s (𝟙 _) P₀.hom) = 𝟙 _ := by
        rw [homMap_comp (coherentRelativeConeSourceChange s (𝟙 _) P₀.hom).inv_hom_id _ _ _ _ rfl rfl]
        rfl
      calc SimplicialPresheafDiagram.component
            ((coherentStraighteningSourceChange s (𝟙 _)).inv.app P₀)
            (i₀.obj straighteningPointObject)
          = 𝟙 _ ≫ SimplicialPresheafDiagram.component
              ((coherentStraighteningSourceChange s (𝟙 _)).inv.app P₀)
              (i₀.obj straighteningPointObject) := (Category.id_comp _).symm
        _ = (homMap c₂
              (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject)) hb2)
              (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf2) ≫
            homMap (coherentRelativeConeSourceChange s (𝟙 _) P₀.hom).hom
              (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject))
                (coherentRelativeConeSourceChange_base s (𝟙 _) P₀.hom))
              (coherentRelativeConeSourceChange_apex s (𝟙 _) P₀.hom)) ≫
            SimplicialPresheafDiagram.component
              ((coherentStraighteningSourceChange s (𝟙 _)).inv.app P₀)
              (i₀.obj straighteningPointObject) := congrArg (· ≫ _) hinv_l.symm
        _ = homMap c₂
              (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject)) hb2)
              (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf2) ≫
            (homMap (coherentRelativeConeSourceChange s (𝟙 _) P₀.hom).hom
              (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject))
                (coherentRelativeConeSourceChange_base s (𝟙 _) P₀.hom))
              (coherentRelativeConeSourceChange_apex s (𝟙 _) P₀.hom) ≫
            SimplicialPresheafDiagram.component
              ((coherentStraighteningSourceChange s (𝟙 _)).inv.app P₀)
              (i₀.obj straighteningPointObject)) := Category.assoc _ _ _
        _ = homMap c₂
              (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject)) hb2)
              (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf2) ≫ 𝟙 _ :=
            congrArg (_ ≫ ·) hcmp
        _ = _ := Category.comp_id _
    have hc3 : SimplicialPresheafDiagram.component
        (targetUnit (𝟙 _) (coherentRealization.map q) (Over.mk X.hom.hom))
        (i₀.obj straighteningPointObject) =
        homMap c₃
          (congrArg (fun k ↦ k.obj (i₀.obj straighteningPointObject))
            (coneTargetMap_base (𝟙 _) r (P₀.hom ≫ s)))
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left))
            (coneTargetMap_free (𝟙 _) r (P₀.hom ≫ s))) :=
      targetUnit_component (𝟙 _) r (Over.mk (P₀.hom ≫ s)) (i₀.obj straighteningPointObject)
    have hc4 : SimplicialPresheafDiagram.component
        ((eqToIso (congrArg coherentStraighteningFunctor
          ((Category.id_comp (coherentRealization.map q)).trans
            (Category.comp_id (coherentRealization.map q)).symm))).hom.app (Over.mk X.hom.hom))
        ((coherentRealization.map q).obj (i₀.obj straighteningPointObject)) =
        homMap c₄
          (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) (isoFromLeg_inr hl4))
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) (isoFromLeg_inl hl4)) :=
      heqToIso_comp ((Category.id_comp r).trans (Category.comp_id r).symm)
        (Over.mk (P₀.hom ≫ s)) (r.obj (i₀.obj straighteningPointObject)) hl4
    have hc5 : SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange q (𝟙 _)).inv.app (Over.mk X.hom.hom))
        ((coherentRealization.map q).obj (i₀.obj straighteningPointObject)) =
        homMap c₅
          (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) hb5)
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf5) := by
      have hinv := (coherentStraighteningSourceChange q (𝟙 _)).hom_inv_id_app (Over.mk X.hom.hom)
      have hcmp := congrArg (fun k ↦ SimplicialPresheafDiagram.component k (r.obj (i₀.obj straighteningPointObject))) hinv
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id,
        coherentStraighteningSourceChange_hom_component] at hcmp
      have hinv_l : homMap c₅
            (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) hb5)
            (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf5) ≫
          homMap (coherentRelativeConeSourceChange q (𝟙 _) (P₀.hom ≫ s)).hom
            (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject)))
              (coherentRelativeConeSourceChange_base q (𝟙 _) (P₀.hom ≫ s)))
            (coherentRelativeConeSourceChange_apex q (𝟙 _) (P₀.hom ≫ s)) = 𝟙 _ := by
        rw [homMap_comp (coherentRelativeConeSourceChange q (𝟙 _) (P₀.hom ≫ s)).inv_hom_id _ _ _ _ rfl rfl]
        rfl
      calc SimplicialPresheafDiagram.component
            ((coherentStraighteningSourceChange q (𝟙 _)).inv.app (Over.mk X.hom.hom))
            (r.obj (i₀.obj straighteningPointObject))
          = 𝟙 _ ≫ SimplicialPresheafDiagram.component
              ((coherentStraighteningSourceChange q (𝟙 _)).inv.app (Over.mk X.hom.hom))
              (r.obj (i₀.obj straighteningPointObject)) := (Category.id_comp _).symm
        _ = (homMap c₅
              (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) hb5)
              (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf5) ≫
            homMap (coherentRelativeConeSourceChange q (𝟙 _) (P₀.hom ≫ s)).hom
              (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject)))
                (coherentRelativeConeSourceChange_base q (𝟙 _) (P₀.hom ≫ s)))
              (coherentRelativeConeSourceChange_apex q (𝟙 _) (P₀.hom ≫ s))) ≫
            SimplicialPresheafDiagram.component
              ((coherentStraighteningSourceChange q (𝟙 _)).inv.app (Over.mk X.hom.hom))
              (r.obj (i₀.obj straighteningPointObject)) := congrArg (· ≫ _) hinv_l.symm
        _ = homMap c₅
              (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) hb5)
              (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf5) ≫
            (homMap (coherentRelativeConeSourceChange q (𝟙 _) (P₀.hom ≫ s)).hom
              (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject)))
                (coherentRelativeConeSourceChange_base q (𝟙 _) (P₀.hom ≫ s)))
              (coherentRelativeConeSourceChange_apex q (𝟙 _) (P₀.hom ≫ s)) ≫
            SimplicialPresheafDiagram.component
              ((coherentStraighteningSourceChange q (𝟙 _)).inv.app (Over.mk X.hom.hom))
              (r.obj (i₀.obj straighteningPointObject))) := Category.assoc _ _ _
        _ = homMap c₅
              (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) hb5)
              (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) hf5) ≫ 𝟙 _ :=
            congrArg (_ ≫ ·) hcmp
        _ = _ := Category.comp_id _
    have hc6 : SimplicialPresheafDiagram.component
        ((coherentStraighteningFunctor (𝟙 _)).map ((Over.post MarkedSSet.forget).map eX'.hom))
        (r.obj (i₀.obj straighteningPointObject)) =
        homMap c₆
          (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) hb6)
          (coherentRelativeConeMap_apex (𝟙 _) (𝟙 P₀.left) _) :=
      coherentStraighteningFunctor_map_component (𝟙 _) _ _
    have hc7 : SimplicialPresheafDiagram.component
        ((coherentStraighteningSourceChange s' (𝟙 _)).hom.app P₀)
        (r.obj (i₀.obj straighteningPointObject)) =
        homMap c₇
          (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject)))
            (coherentRelativeConeSourceChange_base s' (𝟙 _) P₀.hom))
          (coherentRelativeConeSourceChange_apex s' (𝟙 _) P₀.hom) :=
      coherentStraighteningSourceChange_hom_component s' (𝟙 _) P₀ _
    have hc8 : SimplicialPresheafDiagram.component
        ((eqToIso (congrArg coherentStraighteningFunctor
          ((Category.comp_id i₁).trans (hi.symm.trans (Category.id_comp (i₀ ≫ r)).symm)))).hom.app P₀)
        (r.obj (i₀.obj straighteningPointObject)) =
        homMap c₈
          (congrArg (fun k ↦ k.obj (r.obj (i₀.obj straighteningPointObject))) (isoFromLeg_inr hl8))
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) (isoFromLeg_inl hl8)) :=
      heqToIso_comp
        ((Category.comp_id i₁).trans (hi.symm.trans (Category.id_comp (i₀ ≫ r)).symm))
        P₀ (r.obj (i₀.obj straighteningPointObject)) hl8
    have hc9 : SimplicialPresheafDiagram.component
        (targetUnit (𝟙 _) (i₀ ≫ r) P₀) straighteningPointObject =
        homMap (coneTargetMap (𝟙 _) (i₀ ≫ r) P₀.hom)
          (congrArg (fun k ↦ k.obj straighteningPointObject) (coneTargetMap_base (𝟙 _) (i₀ ≫ r) P₀.hom))
          (congrArg (fun k ↦ k.obj (coherentConeVertex P₀.left)) (coneTargetMap_free (𝟙 _) (i₀ ≫ r) P₀.hom)) :=
      targetUnit_component (𝟙 _) (i₀ ≫ r) P₀ straighteningPointObject
    refine (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·)
      (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·)
        (congrArg₂ (· ≫ ·) hc0 hc1) hc2) hc3) hc4) hc5) hc6) hc7) hc8).trans ?_
    refine Eq.trans ?_ hc9.symm
    exact homMap_comp9 hcone
  -- Now transport `hMain` through `extendConstantIso_restrict_naturality`!
  let eD := (extendConstantIso i₀).app N
  let eE := (extendConstantIso (i₀ ≫ r)).app N
  have hFree : (e1 ≪≫ eD).inv ≫ markedStraighteningPushforwardMap q X ≫
      (MarkedSimplicialPresheafDiagram.restrict r).map (e2 ≪≫ eE).hom =
      freeMarkedDiagramRestrictMap r (i₀.obj straighteningPointObject) N := by
    rw [Iso.trans_inv, Iso.trans_hom, (MarkedSimplicialPresheafDiagram.restrict r).map_comp]
    have hassoc : (eD.inv ≫ e1.inv) ≫ markedStraighteningPushforwardMap q X ≫
        (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom ≫
        (MarkedSimplicialPresheafDiagram.restrict r).map eE.hom =
      eD.inv ≫ (e1.inv ≫ markedStraighteningPushforwardMap q X ≫
        (MarkedSimplicialPresheafDiagram.restrict r).map e2.hom) ≫
        (MarkedSimplicialPresheafDiagram.restrict r).map eE.hom := by
      simp only [Category.assoc]
    rw [hassoc, hMain]
    exact extendConstantIso_restrict_naturality i₀ r N
  have hComp := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x) hFree
  have hW : simplicialGeometricWeakEquivalences (r.map x (i₀.obj straighteningPointObject)) :=
    simplicialGeometricWeakEquivalences_of_isWeaklyContractible (r.map x (i₀.obj straighteningPointObject)) hW1 hW2
  have hSharp : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSSet.sharp.map (r.map x (i₀.obj straighteningPointObject)) ▷ N) :=
    sharp_map_whiskerRight_absoluteCartesianEquivalence _ hW N
  have hFMR : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        (freeMarkedDiagramRestrictMap r (i₀.obj straighteningPointObject) N) x) := by
    rw [← absoluteCartesianEquivalences_iff_of_iso_right _
      (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ x)),
      freeMarkedDiagramRestrictMap_component]
    exact hSharp
  rw [← hComp] at hFMR
  change MarkedSSet.absoluteCartesianEquivalences
      ((MarkedSimplicialPresheafDiagram.evaluateAt x).map
        ((e1 ≪≫ eD).inv ≫ markedStraighteningPushforwardMap q X ≫
          (MarkedSimplicialPresheafDiagram.restrict r).map (e2 ≪≫ eE).hom)) at hFMR
  rw [(MarkedSimplicialPresheafDiagram.evaluateAt x).map_comp,
    (MarkedSimplicialPresheafDiagram.evaluateAt x).map_comp] at hFMR
  have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt x).map (e1 ≪≫ eD).inv) :=
    inferInstance
  have : IsIso ((MarkedSimplicialPresheafDiagram.evaluateAt x).map
      ((MarkedSimplicialPresheafDiagram.restrict r).map (e2 ≪≫ eE).hom)) :=
    inferInstance
  exact (absoluteCartesianEquivalences_iff_of_iso_right _ _).1
    ((absoluteCartesianEquivalences_iff_of_iso_left _ _).1 hFMR)

/-- The last-coface inclusion `A♭ ⊗ Δ[m]♯ ⟶ A♭ ⊗ Δ[m + 1]♯` induces an absolute Cartesian
equivalence on `St⁺_{Δ[m + 1]}` at every vertex `j.castSucc` (`j : Fin (m + 1)`). -/
theorem retraction_face_straightening_cartesianEquivalence (m : ℕ) (A : SSet.{u})
    (j : Fin (m + 1)) :
    MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj Δ[m + 1]))).map
          (markedFlatSimplexLastCoface A m))
        (vertexLabel (𝟙 (coherentRealization.obj Δ[m + 1]))
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc)))) := by
  let δ := SimplexCategory.δ (Fin.last (m + 1))
  let σ := SimplexCategory.σ (Fin.last m)
  let q := stdSimplex.map σ
  let r := coherentRealization.map q
  let s_j := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc)
  let x_j := vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u}))) s_j
  let y_j := vertexLabel (𝟙 (coherentRealization.obj (Δ[m] : SSet.{u})))
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j))
  have hrx : r.obj x_j = y_j := by
    change (coherentRealization.map s_j ≫ coherentRealization.map q).obj straighteningPointObject = _
    rw [← coherentRealization.map_comp, ← stdSimplex.map_comp]
    congr 2
    have hconst : SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc ≫ σ = SimplexCategory.const ⦋0⦌ ⦋m⦌ j := by
      ext k
      have hδσ : δ ≫ σ = 𝟙 ⦋m⦌ := SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
      have h1 := congrArg (fun f : ⦋m⦌ ⟶ ⦋m⦌ ↦ (f.toOrderHom j).val) hδσ
      change (σ.toOrderHom ((Fin.last (m + 1)).succAbove j)).val = j.val at h1
      rw [congrFun Fin.succAbove_last j] at h1
      exact h1
    exact congrArg stdSimplex.map hconst
  -- The final-vertex marked anodyne maps `b_m` and `b_{m+1}`
  let v_m := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m))
  let v_m1 := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)))
  let v_mδ := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last m).castSucc)
  let eFin := markedFinalFiberInclusion A
  have heFin_anodyne := markedAnodyne_markedFinalFiberInclusion A
  have hSt_anodyne {k : ℕ} {U V : MarkedSSetOver (Δ[k] : SSet.{u})} (u : U ⟶ V)
      (hu : MarkedSSet.markedAnodyne u.left) (z : coherentRealization.obj (Δ[k] : SSet.{u})) :
      MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map u) z) :=
    projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
      (coherentMarkedStraightening_map_projectiveTrivialCofibration (𝟙 _) u hu) z
  -- The retraction map `g : (Over.map q♯).obj (M_{m+1}) ⟶ M_m`
  let g : (Over.map (MarkedSSet.sharp.map q)).obj (markedFlatSimplexOver A (m + 1)) ⟶
      markedFlatSimplexOver A m :=
    Over.homMk (MarkedSSet.flat.obj A ◁ MarkedSSet.sharp.map q)
      (MarkedSSet.hom_ext (whiskerLeft_snd A q))
  let R : (coherentMarkedStraighteningFunctor (𝟙 _)).obj (markedFlatSimplexOver A (m + 1)) ⟶
      (MarkedSimplicialPresheafDiagram.restrict r).obj
        ((coherentMarkedStraighteningFunctor (𝟙 _)).obj (markedFlatSimplexOver A m)) :=
    markedStraighteningPushforwardMap q (markedFlatSimplexOver A (m + 1)) ≫
      (MarkedSimplicialPresheafDiagram.restrict r).map
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map g)
  -- Step 1: `R` at `x_j` is an absolute Cartesian equivalence (compare via `eFin (m + 1)`).
  have hR_eq : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component R x_j) := by
    let eV : (Over.map (MarkedSSet.sharp.map q)).obj ((markedVertexInclusion v_m1).obj (MarkedSSet.flat.obj A)) ≅
        (markedVertexInclusion v_m).obj (MarkedSSet.flat.obj A) :=
      Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ MarkedSSet.isTerminalSharpPoint.from _ ≫ MarkedSSet.sharp.map v_m =
          (MarkedSSet.isTerminalSharpPoint.from _ ≫ MarkedSSet.sharp.map v_m1) ≫ MarkedSSet.sharp.map q
        rw [Category.id_comp, Category.assoc, ← MarkedSSet.sharp.map_comp]
        congr 2
        rw [← stdSimplex.map_comp, const_last_comp_lastDegeneracy])
    have hsq : (Over.map (MarkedSSet.sharp.map q)).map (eFin (m + 1)) ≫ g = eV.hom ≫ eFin m := by
      apply Over.OverMorphism.ext
      apply CartesianMonoidalCategory.hom_ext
      · change (eFin (m + 1)).left ≫ (MarkedSSet.flat.obj A ◁ MarkedSSet.sharp.map q) ≫ fst _ _ =
          𝟙 _ ≫ (eFin m).left ≫ fst _ _
        rw [Category.id_comp, whiskerLeft_fst]
        dsimp only [eFin, markedFinalFiberInclusion]
        exact (lift_fst _ _).trans (lift_fst _ _).symm
      · change (eFin (m + 1)).left ≫ (MarkedSSet.flat.obj A ◁ MarkedSSet.sharp.map q) ≫ snd _ _ =
          𝟙 _ ≫ (eFin m).left ≫ snd _ _
        rw [Category.id_comp, whiskerLeft_snd, ← Category.assoc]
        dsimp only [eFin]
        rw [markedFinalFiberInclusion_left, markedFinalFiberInclusion_left,
          lift_snd, lift_snd, Category.assoc, ← MarkedSSet.sharp.map_comp]
        congr 2
        rw [← stdSimplex.map_comp, const_last_comp_lastDegeneracy]
    have hnat : (coherentMarkedStraighteningFunctor (𝟙 _)).map (eFin (m + 1)) ≫ R =
        markedStraighteningPushforwardMap q ((markedVertexInclusion v_m1).obj (MarkedSSet.flat.obj A)) ≫
          (MarkedSimplicialPresheafDiagram.restrict r).map
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV.hom ≫ eFin m)) := by
      dsimp only [R]
      rw [← Category.assoc, markedStraighteningPushforwardMap_naturality, Category.assoc,
        ← (MarkedSimplicialPresheafDiagram.restrict r).map_comp,
        ← (coherentMarkedStraighteningFunctor (𝟙 _)).map_comp, hsq]
    have hPushV : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          (markedStraighteningPushforwardMap q ((markedVertexInclusion v_m1).obj (MarkedSSet.flat.obj A))) x_j) := by
      apply markedStraighteningPushforwardMap_vertex_cartesianEquivalence q v_m1 (MarkedSSet.flat.obj A) x_j
      · exact coherentRealization_stdSimplex_hom_isWeaklyContractible (Fin.le_last j.castSucc)
      · have hrl : r.obj (vertexLabel (𝟙 _) v_m1) = vertexLabel (𝟙 _) v_m := by
          change (coherentRealization.map v_m1 ≫ coherentRealization.map q).obj straighteningPointObject = _
          rw [← coherentRealization.map_comp, ← stdSimplex.map_comp, const_last_comp_lastDegeneracy]
          rfl
        rw [hrx, hrl]
        exact coherentRealization_stdSimplex_hom_isWeaklyContractible (Fin.le_last j)
    have hBot : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict r).map
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV.hom ≫ eFin m))) x_j) := by
      rw [← absoluteCartesianEquivalences_iff_of_iso_right _
        (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ x_j)),
        restrict_component_eqToHom_local, absoluteCartesianEquivalences_iff_of_iso_left]
      have hgen : ∀ (z : coherentRealization.obj (Δ[m] : SSet.{u})) (hz : z = y_j),
          MarkedSSet.absoluteCartesianEquivalences
            (MarkedSimplicialPresheafDiagram.component
              ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV.hom ≫ eFin m)) z) := by
        intro z hz; subst hz
        have : IsIso (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map eV.hom) y_j) :=
          (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map_isIso _
        have hcomp : MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV.hom ≫ eFin m)) y_j =
          MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map eV.hom) y_j ≫
          MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eFin m)) y_j := by
          change (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV.hom ≫ eFin m)) = _
          rw [(coherentMarkedStraighteningFunctor (𝟙 _)).map_comp,
            (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map_comp]
          rfl
        rw [hcomp]
        exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).2 (hSt_anodyne (eFin m) (heFin_anodyne m) y_j)
      exact hgen (r.obj x_j) hrx
    have hRHS : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eFin (m + 1)) ≫ R) x_j) := by
      rw [hnat]
      change MarkedSSet.absoluteCartesianEquivalences
        ((MarkedSimplicialPresheafDiagram.evaluateAt x_j).map (_ ≫ _))
      rw [(MarkedSimplicialPresheafDiagram.evaluateAt x_j).map_comp]
      exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hPushV hBot
    change MarkedSSet.absoluteCartesianEquivalences
      ((MarkedSimplicialPresheafDiagram.evaluateAt x_j).map (_ ≫ R)) at hRHS
    rw [(MarkedSimplicialPresheafDiagram.evaluateAt x_j).map_comp] at hRHS
    exact MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _
      (hSt_anodyne (eFin (m + 1)) (heFin_anodyne (m + 1)) x_j) hRHS
  -- Step 2: `St⁺(markedFlatSimplexLastCoface A m) ≫ R` at `x_j` is an absolute Cartesian equivalence
  -- (compare via `(Over.map δ♯).map (eFin m)`).
  have hComp_eq : MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map (markedFlatSimplexLastCoface A m) ≫ R) x_j) := by
    let eVδ : (markedVertexInclusion v_mδ).obj (MarkedSSet.flat.obj A) ≅
        (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
          ((markedVertexInclusion v_m).obj (MarkedSSet.flat.obj A)) :=
      Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ (MarkedSSet.isTerminalSharpPoint.from _ ≫ MarkedSSet.sharp.map v_m) ≫
            MarkedSSet.sharp.map (stdSimplex.map δ) =
          MarkedSSet.isTerminalSharpPoint.from _ ≫ MarkedSSet.sharp.map v_mδ
        rw [Category.id_comp, Category.assoc, ← MarkedSSet.sharp.map_comp]
        congr 2
        rw [← stdSimplex.map_comp, const_comp_lastCoface])
    let b_δ : (markedVertexInclusion v_mδ).obj (MarkedSSet.flat.obj A) ⟶
        (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj (markedFlatSimplexOver A m) :=
      eVδ.hom ≫ (Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).map (eFin m)
    have hb_δ_anodyne : MarkedSSet.markedAnodyne b_δ.left := by
      have h1 : b_δ.left = (eFin m).left := by
        change 𝟙 _ ≫ (eFin m).left = (eFin m).left
        exact Category.id_comp _
      rw [h1]
      exact heFin_anodyne m
    let eV2 : (Over.map (MarkedSSet.sharp.map q)).obj ((markedVertexInclusion v_mδ).obj (MarkedSSet.flat.obj A)) ≅
        (markedVertexInclusion v_m).obj (MarkedSSet.flat.obj A) :=
      Over.isoMk (Iso.refl _) (by
        change 𝟙 _ ≫ MarkedSSet.isTerminalSharpPoint.from _ ≫ MarkedSSet.sharp.map v_m =
          (MarkedSSet.isTerminalSharpPoint.from _ ≫ MarkedSSet.sharp.map v_mδ) ≫ MarkedSSet.sharp.map q
        rw [Category.id_comp, Category.assoc, ← MarkedSSet.sharp.map_comp]
        congr 2
        rw [← stdSimplex.map_comp, const_castSucc_comp_lastDegeneracy])
    have hsq2 : (Over.map (MarkedSSet.sharp.map q)).map (b_δ ≫ markedFlatSimplexLastCoface A m) ≫ g =
        eV2.hom ≫ eFin m := by
      apply Over.OverMorphism.ext
      apply MarkedSSet.hom_ext
      have hδσ0 : δ ≫ σ = 𝟙 ⦋m⦌ := SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
      have hδσ : stdSimplex.map δ ≫ q = 𝟙 (Δ[m] : SSet.{u}) := by
        rw [← stdSimplex.map_comp, hδσ0, CategoryTheory.Functor.map_id stdSimplex ⦋m⦌]
      change (((𝟙 A ≫ (eFin m).left.hom) ≫ A ◁ stdSimplex.map δ) ≫ A ◁ q) =
        𝟙 A ≫ (eFin m).left.hom
      simp only [Category.id_comp, Category.assoc, ← whiskerLeft_comp, hδσ, whiskerLeft_id]
      exact Category.comp_id _
    have hnat2 : (coherentMarkedStraighteningFunctor (𝟙 _)).map b_δ ≫
        (coherentMarkedStraighteningFunctor (𝟙 _)).map (markedFlatSimplexLastCoface A m) ≫ R =
        markedStraighteningPushforwardMap q ((markedVertexInclusion v_mδ).obj (MarkedSSet.flat.obj A)) ≫
          (MarkedSimplicialPresheafDiagram.restrict r).map
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV2.hom ≫ eFin m)) := by
      dsimp only [R]
      rw [← Category.assoc, ← Category.assoc,
        ← (coherentMarkedStraighteningFunctor (𝟙 _)).map_comp,
        markedStraighteningPushforwardMap_naturality, Category.assoc,
        ← (MarkedSimplicialPresheafDiagram.restrict r).map_comp,
        ← (coherentMarkedStraighteningFunctor (𝟙 _)).map_comp, hsq2]
    have hPushV2 : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          (markedStraighteningPushforwardMap q ((markedVertexInclusion v_mδ).obj (MarkedSSet.flat.obj A))) x_j) := by
      apply markedStraighteningPushforwardMap_vertex_cartesianEquivalence q v_mδ (MarkedSSet.flat.obj A) x_j
      · exact coherentRealization_stdSimplex_hom_isWeaklyContractible
          (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))
      · have hrl : r.obj (vertexLabel (𝟙 _) v_mδ) = vertexLabel (𝟙 _) v_m := by
          change (coherentRealization.map v_mδ ≫ coherentRealization.map q).obj straighteningPointObject = _
          rw [← coherentRealization.map_comp, ← stdSimplex.map_comp, const_castSucc_comp_lastDegeneracy]
          rfl
        rw [hrx, hrl]
        exact coherentRealization_stdSimplex_hom_isWeaklyContractible (Fin.le_last j)
    have hBot2 : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.restrict r).map
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV2.hom ≫ eFin m))) x_j) := by
      rw [← absoluteCartesianEquivalences_iff_of_iso_right _
        (eqToHom (MarkedSimplicialPresheafDiagram.restrict_value r _ x_j)),
        restrict_component_eqToHom_local, absoluteCartesianEquivalences_iff_of_iso_left]
      have hgen : ∀ (z : coherentRealization.obj (Δ[m] : SSet.{u})) (hz : z = y_j),
          MarkedSSet.absoluteCartesianEquivalences
            (MarkedSimplicialPresheafDiagram.component
              ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV2.hom ≫ eFin m)) z) := by
        intro z hz; subst hz
        have : IsIso (MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map eV2.hom) y_j) :=
          (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map_isIso _
        have hcomp : MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV2.hom ≫ eFin m)) y_j =
          MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map eV2.hom) y_j ≫
          MarkedSimplicialPresheafDiagram.component
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eFin m)) y_j := by
          change (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map
            ((coherentMarkedStraighteningFunctor (𝟙 _)).map (eV2.hom ≫ eFin m)) = _
          rw [(coherentMarkedStraighteningFunctor (𝟙 _)).map_comp,
            (MarkedSimplicialPresheafDiagram.evaluateAt y_j).map_comp]
          rfl
        rw [hcomp]
        exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).2 (hSt_anodyne (eFin m) (heFin_anodyne m) y_j)
      exact hgen (r.obj x_j) hrx
    have hRHS2 : MarkedSSet.absoluteCartesianEquivalences
        (MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor (𝟙 _)).map b_δ ≫
            (coherentMarkedStraighteningFunctor (𝟙 _)).map (markedFlatSimplexLastCoface A m) ≫ R) x_j) := by
      rw [hnat2]
      change MarkedSSet.absoluteCartesianEquivalences
        ((MarkedSimplicialPresheafDiagram.evaluateAt x_j).map (_ ≫ _))
      rw [(MarkedSimplicialPresheafDiagram.evaluateAt x_j).map_comp]
      exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hPushV2 hBot2
    change MarkedSSet.absoluteCartesianEquivalences
      ((MarkedSimplicialPresheafDiagram.evaluateAt x_j).map (_ ≫ _)) at hRHS2
    rw [(MarkedSimplicialPresheafDiagram.evaluateAt x_j).map_comp] at hRHS2
    exact MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _
      (hSt_anodyne b_δ hb_δ_anodyne x_j) hRHS2
  -- Step 3: 2-out-of-3 from `hComp_eq` and `hR_eq`!
  change MarkedSSet.absoluteCartesianEquivalences
    ((MarkedSimplicialPresheafDiagram.evaluateAt x_j).map (_ ≫ R)) at hComp_eq
  rw [(MarkedSimplicialPresheafDiagram.evaluateAt x_j).map_comp] at hComp_eq
  exact MarkedSSet.absoluteCartesianEquivalences.of_postcomp _ _ hR_eq hComp_eq

end LastCofaceRetraction

/-! ## Section 4: HTT Lemma 3.2.3.3 -/

section Lemma3233

/-- **HTT Lemma 3.2.3.3** (April 9, 2017, printed pp. 189–191).
For every contravariant diagram `D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}` and every vertex
`i : Fin (n + 1)` of `Δ[n]`, the vertex-fiber comparison map
`ψ_i^{M^♮(D)} : T((M^♮(D))_i) ⟶ St⁺_{Δ[n]}(M^♮(D))(i)` is an absolute Cartesian equivalence. -/
theorem markedStraighteningFiberComparison_mappingSimplex_cartesianEquivalence
    (n : ℕ) (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :
    MarkedSSet.absoluteCartesianEquivalences
      (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
        (markedCartesianMappingSimplexOver D)) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    let s := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1))
    let e0 := cartesianMappingSimplexZeroIso D
    let eM : markedCartesianMappingSimplex D ≅ MarkedSSet.flat.obj (D.obj (op 0)) :=
      { hom :=
          { hom := e0.hom
            map_mem := fun {e} he ↦ by
              let w := SSet.yonedaEquiv e
              have hw : w.2 ∈ (D.obj (op (mappingSimplexLastVertex w.1))).degenerate 1 := he
              have h0 : mappingSimplexLastVertex w.1 = 0 := Fin.eq_zero _
              have hw0 : (SSet.yonedaEquiv (e ≫ e0.hom)) ∈ (D.obj (op 0)).degenerate 1 := by
                have hinv : e0.inv.app (op ⦋1⦌) (SSet.yonedaEquiv (e ≫ e0.hom)) = w := by
                  rw [SSet.yonedaEquiv_comp]
                  change (e0.hom ≫ e0.inv).app (op ⦋1⦌) w = w
                  rw [e0.hom_inv_id]; rfl
                rw [cartesianMappingSimplexZeroIso_inv_app] at hinv
                have hgen : ∀ (k : Fin 1) (hk : k = 0) (v : (D.obj (op k)) _⦋1⦌),
                    v ∈ (D.obj (op k)).degenerate 1 → HEq (SSet.yonedaEquiv (e ≫ e0.hom)) v →
                      SSet.yonedaEquiv (e ≫ e0.hom) ∈ (D.obj (op 0)).degenerate 1 := by
                  intro k hk v hv hq; subst hk; rw [eq_of_heq hq]; exact hv
                exact hgen _ h0 w.2 hw (Sigma.mk.inj_iff.mp hinv).2
              simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hw0
              obtain ⟨k₀, v, hv⟩ := hw0
              have hk₀ : k₀ = 0 := Fin.eq_zero k₀
              subst hk₀
              refine ⟨v, SSet.yonedaEquiv.injective ?_⟩
              rw [yonedaEquiv_const_one]
              exact hv }
        inv :=
          { hom := e0.inv
            map_mem := fun {e} he ↦ by
              obtain ⟨v, hv⟩ := he
              change (SSet.yonedaEquiv (e ≫ e0.inv)).2 ∈
                (D.obj (op (mappingSimplexLastVertex (SSet.yonedaEquiv (e ≫ e0.inv)).1))).degenerate 1
              rw [SSet.yonedaEquiv_comp, cartesianMappingSimplexZeroIso_inv_app]
              rw [← hv, yonedaEquiv_const_one]
              simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]
              exact ⟨0, v, rfl⟩ }
        hom_inv_id := MarkedSSet.hom_ext e0.hom_inv_id
        inv_hom_id := MarkedSSet.hom_ext e0.inv_hom_id }
    let eOver : (markedVertexInclusion s).obj (MarkedSSet.flat.obj (D.obj (op 0))) ≅
        markedCartesianMappingSimplexOver D :=
      Over.isoMk eM.symm (MarkedSSet.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _))
    have : Mono s := mono_vertexMap (0 : Fin 1)
    have hnat := markedStraighteningFiberComparison_naturality
      (𝟙 (coherentRealization.obj (Δ[0] : SSet.{u}))) s eOver.hom
    have : IsIso (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj (Δ[0] : SSet.{u}))) s
        ((markedVertexInclusion s).obj (MarkedSSet.flat.obj (D.obj (op 0))))) :=
      isIso_markedStraighteningFiberComparison_vertexInclusion s
        (coherentRealization_stdSimplex_end_subsingleton (0 : Fin 1)) _
    have : IsIso (markedPointStraighteningFunctor.map ((markedVertexFiber s).map eOver.hom)) :=
      inferInstance
    have : IsIso (MarkedSimplicialPresheafDiagram.component
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map eOver.hom)
        (vertexLabel (𝟙 _) s)) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel (𝟙 _) s)).map_isIso
        ((coherentMarkedStraighteningFunctor (𝟙 _)).map eOver.hom)
    have : IsIso (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj (Δ[0] : SSet.{u}))) s
        (markedCartesianMappingSimplexOver D)) := by
      have : IsIso (markedPointStraighteningFunctor.map ((markedVertexFiber s).map eOver.hom) ≫
          markedStraighteningFiberComparison (𝟙 (coherentRealization.obj (Δ[0] : SSet.{u}))) s
            (markedCartesianMappingSimplexOver D)) := by
        rw [hnat]
        infer_instance
      exact IsIso.of_isIso_comp_left
        (markedPointStraighteningFunctor.map ((markedVertexFiber s).map eOver.hom)) _
    exact absoluteCartesianEquivalences_of_isIso_local _
  | succ m ih =>
    let δ := SimplexCategory.δ (Fin.last (m + 1))
    let D' := δ.toOrderHom.toFunctor.op ⋙ D
    let A := D.obj (op (Fin.last (m + 1)))
    have hpo := isPushout_markedCartesianMappingSimplex_lastCoface D
    let St := coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u})))
    have hpoSt : ∀ (k : Fin (m + 2)),
        let x_k := vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u})))
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k))
        IsPushout
          (MarkedSimplicialPresheafDiagram.component (St.map (markedFlatSimplexLastCoface A m)) x_k)
          (MarkedSimplicialPresheafDiagram.component (St.map (markedMappingSimplexLastFaceFinalMap D)) x_k)
          (MarkedSimplicialPresheafDiagram.component (St.map (markedMappingSimplexFinalProductOver D)) x_k)
          (MarkedSimplicialPresheafDiagram.component (St.map (markedMappingSimplexLastCofaceMap D)) x_k) := fun k ↦ by
      let x_k := vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u})))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ k))
      let : PreservesColimitsOfShape (ULiftHom.{u} (ULift.{u} WalkingSpan))
          (MarkedSimplicialPresheafDiagram.evaluateAt x_k) :=
        evaluateAt_preservesColimitsOfShape x_k
      let : PreservesColimitsOfShape WalkingSpan (MarkedSimplicialPresheafDiagram.evaluateAt x_k) :=
        preservesColimitsOfShape_of_equiv (ULiftHomULiftCategory.equiv.{u, u} WalkingSpan).symm _
      let : PreservesColimitsOfShape WalkingSpan (St ⋙ MarkedSimplicialPresheafDiagram.evaluateAt x_k) :=
        comp_preservesColimitsOfShape St (MarkedSimplicialPresheafDiagram.evaluateAt x_k)
      exact hpo.map (St ⋙ MarkedSimplicialPresheafDiagram.evaluateAt x_k)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · -- Case `i = Fin.last (m + 1)`
      let x_last := vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u})))
        (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))))
      let k := coherentRealization.map (stdSimplex.map δ)
      let eSrc : Over.map (MarkedSSet.sharp.map (stdSimplex.map δ)) ⋙ St ≅
          coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[m] : SSet.{u}))) ⋙
            MarkedSimplicialPresheafDiagram.extend k :=
        coherentMarkedStraighteningSourceChange (stdSimplex.map δ) (𝟙 _) ≪≫
          eqToIso (congrArg coherentMarkedStraighteningFunctor
            ((Category.comp_id k).trans (Category.id_comp k).symm)) ≪≫
          coherentMarkedStraighteningTargetChange (𝟙 _) k
      have hInitObj : ∀ Y : MarkedSSetOver (Δ[m] : SSet.{u}),
          IsInitial ((St.obj ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj Y)).value x_last) :=
        fun Y ↦ (isInitial_extend_value_of_isEmpty k
          ((coherentMarkedStraighteningFunctor (𝟙 _)).obj Y) x_last
          (coherentRealization_lastFace_empty_from_last m)).ofIso
            ((MarkedSimplicialPresheafDiagram.evaluateAt x_last).mapIso (eSrc.app Y)).symm
      have hInit1 := hInitObj (markedFlatSimplexOver A m)
      have hInit2 := hInitObj (markedCartesianMappingSimplexOver D')
      have : IsIso (MarkedSimplicialPresheafDiagram.component
          (St.map (markedMappingSimplexLastFaceFinalMap D)) x_last) := by
        let inv := hInit2.to ((St.obj ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
          (markedFlatSimplexOver A m))).value x_last)
        refine ⟨⟨inv, hInit1.hom_ext _ _, hInit2.hom_ext _ _⟩⟩
      have : IsIso (MarkedSimplicialPresheafDiagram.component
          (St.map (markedMappingSimplexFinalProductOver D)) x_last) :=
        isIso_inl_of_isPushout_of_isIso_g (hpoSt (Fin.last (m + 1)))
      -- Now precompose `markedMappingSimplexFinalProductOver D` with the final-vertex marked anodyne map!
      let s_last := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1)))
      have : Mono s_last := mono_vertexMap (Fin.last (m + 1))
      let b := markedFinalFiberInclusion A (m + 1)
      have hb_anodyne : MarkedSSet.markedAnodyne b.left :=
        markedAnodyne_markedFinalFiberInclusion A (m + 1)
      let c := b ≫ markedMappingSimplexFinalProductOver D
      have hStc : MarkedSSet.absoluteCartesianEquivalences
          (MarkedSimplicialPresheafDiagram.component (St.map c) x_last) := by
        have hcomp : MarkedSimplicialPresheafDiagram.component (St.map c) x_last =
            MarkedSimplicialPresheafDiagram.component (St.map b) x_last ≫
            MarkedSimplicialPresheafDiagram.component
              (St.map (markedMappingSimplexFinalProductOver D)) x_last := by
          change (MarkedSimplicialPresheafDiagram.evaluateAt x_last).map (St.map (b ≫ _)) = _
          rw [St.map_comp, (MarkedSimplicialPresheafDiagram.evaluateAt x_last).map_comp]
          rfl
        rw [hcomp]
        exact (absoluteCartesianEquivalences_iff_of_iso_right _ _).2
          (projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
            (coherentMarkedStraightening_map_projectiveTrivialCofibration (𝟙 _) b hb_anodyne) x_last)
      -- Check that `(markedVertexFiber s_last).map c` is an isomorphism!
      have : IsIso ((markedVertexFiber s_last).map c) := by
        let eV := cartesianMappingSimplexVertexFiberIso D (Fin.last (m + 1))
        let u := (markedVertexAdjunction s_last).unit.app (MarkedSSet.flat.obj A)
        have : IsIso u := isIso_markedVertexAdjunction_unit s_last _
        -- `u ≫ (markedVertexFiber s_last).map c` is an isomorphism (with inverse `eV.hom` on underlying SSet)
        suffices hIsoComp : IsIso (u ≫ (markedVertexFiber s_last).map c) from
          IsIso.of_isIso_comp_left u _
        let fstL := pullback.fst (markedCartesianMappingSimplexOver D).hom (MarkedSSet.sharp.map s_last)
        let sndL := pullback.snd (markedCartesianMappingSimplexOver D).hom (MarkedSSet.sharp.map s_last)
        let pbLift : ((markedVertexFiber s_last).obj (markedCartesianMappingSimplexOver D)).obj ⟶
            pullback (cartesianMappingSimplexProjection D) s_last :=
          pullback.lift fstL.hom sndL.hom
            (congrArg MarkedSSet.Hom.hom (pullback.condition
              (f := (markedCartesianMappingSimplexOver D).hom) (g := MarkedSSet.sharp.map s_last)))
        let invM : (markedVertexFiber s_last).obj (markedCartesianMappingSimplexOver D) ⟶
            MarkedSSet.flat.obj A :=
          { hom := pbLift ≫ eV.hom
            map_mem := fun {e} he ↦ by
              have he1 : (e ≫ fstL.hom) ∈ cartesianMappingSimplexMarkedEdges D := fstL.map_mem he
              let w := SSet.yonedaEquiv (e ≫ fstL.hom)
              have hw : w.2 ∈ (D.obj (op (mappingSimplexLastVertex w.1))).degenerate 1 := he1
              have hbase : w.1 = SimplexCategory.const ⦋1⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := by
                have hcond := congrArg (fun k ↦ SSet.yonedaEquiv (e ≫ k.hom))
                  (pullback.condition (f := (markedCartesianMappingSimplexOver D).hom)
                    (g := MarkedSSet.sharp.map s_last))
                rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, ← Category.assoc, ← Category.assoc] at hcond
                have h1 : stdSimplex.objEquiv (SSet.yonedaEquiv
                    (e ≫ fstL.hom ≫ cartesianMappingSimplexProjection D)) = w.1 := by
                  rw [← Category.assoc, SSet.yonedaEquiv_comp]
                  exact Equiv.apply_symm_apply stdSimplex.objEquiv.{u} w.1
                have h2 : stdSimplex.objEquiv (SSet.yonedaEquiv
                    (e ≫ sndL.hom ≫ s_last)) =
                    SimplexCategory.const ⦋1⦌ ⦋m + 1⦌ (Fin.last (m + 1)) := by
                  have htriv : e ≫ sndL.hom = stdSimplex.isTerminalObj₀.from Δ[1] :=
                    stdSimplex.isTerminalObj₀.hom_ext _ _
                  rw [← Category.assoc, htriv]
                  have : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ s_last =
                      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋m + 1⦌ (Fin.last (m + 1))) := by
                    have h0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
                        stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
                      stdSimplex.isTerminalObj₀.hom_ext _ _
                    rw [h0, ← stdSimplex.map_comp]
                    rfl
                  rw [this, SSet.yonedaEquiv_map, Equiv.apply_symm_apply]
                rw [← h1]
                exact (congrArg stdSimplex.objEquiv hcond).trans h2
              have hval : SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom)) ∈ A.degenerate 1 := by
                have hinv : (eV.inv ≫ pullback.fst _ _).app (op ⦋1⦌)
                    (SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom))) = w := by
                  rw [SSet.yonedaEquiv_comp]
                  change (pbLift ≫ (eV.hom ≫ eV.inv) ≫ pullback.fst _ _).app (op ⦋1⦌)
                    (SSet.yonedaEquiv e) = w
                  rw [eV.hom_inv_id, Category.id_comp, pullback.lift_fst]
                  exact (SSet.yonedaEquiv_comp e fstL.hom).symm
                rw [cartesianMappingSimplexVertexFiberIso_inv_fst_app] at hinv
                have hgen : ∀ (g : ⦋1⦌ ⟶ ⦋m + 1⦌) (hg : g = SimplexCategory.const ⦋1⦌ ⦋m + 1⦌ (Fin.last (m + 1)))
                    (v : (D.obj (op (mappingSimplexLastVertex g))) _⦋1⦌),
                    v ∈ (D.obj (op (mappingSimplexLastVertex g))).degenerate 1 →
                    HEq (SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom))) v →
                    SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom)) ∈ A.degenerate 1 := by
                  intro g hg v hv hq; subst hg; rw [eq_of_heq hq]; exact hv
                exact hgen w.1 hbase w.2 hw (Sigma.mk.inj_iff.mp hinv).2
              simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hval
              obtain ⟨k₀, v, hv⟩ := hval
              have hk₀ : k₀ = 0 := Fin.eq_zero k₀
              subst hk₀
              refine ⟨v, SSet.yonedaEquiv.injective ?_⟩
              rw [yonedaEquiv_const_one]
              exact hv }
        refine ⟨⟨invM, ?_, ?_⟩⟩
        · apply MarkedSSet.hom_ext
          apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
          have hfst : ∀ (d : SimplexCategoryᵒᵖ) (x : A.obj d),
              ((u ≫ (markedVertexFiber s_last).map c).hom ≫ fstL.hom).app d x =
                ⟨SimplexCategory.const d.unop ⦋m + 1⦌ (Fin.last (m + 1)), x⟩ := by
            intro d x
            have h1 : (u ≫ (markedVertexFiber s_last).map c) ≫ fstL = c.left := by
              change (pullback.lift (𝟙 _) _ _ ≫ pullback.lift (pullback.fst _ _ ≫ c.left) _ _) ≫
                pullback.fst _ _ = c.left
              rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
            rw [← MarkedSSet.comp_hom, h1]
            change (cartesianMappingSimplexFinalProductMap D).app d
              (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋m + 1⦌ (Fin.last (m + 1)))) = _
            rw [cartesianMappingSimplexFinalProductMap_app]
            refine Sigma.ext (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} _) ?_
            have hgen : ∀ (g : d.unop ⟶ ⦋m + 1⦌) (hg : g = SimplexCategory.const d.unop ⦋m + 1⦌ (Fin.last (m + 1))),
                HEq ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex g))).op).app d x) x := by
              intro g hg; subst hg
              have hmap : D.map (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 _ := by
                have : (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 (op (Fin.last (m + 1))) :=
                  Subsingleton.elim _ _
                rw [this, D.map_id]
              exact heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app hmap d) x)
            exact hgen _ (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} _)
          have hBack : ((u ≫ (markedVertexFiber s_last).map c).hom ≫ pbLift).app d x = eV.inv.app d x := by
            have hpb : (u ≫ (markedVertexFiber s_last).map c).hom ≫ pbLift = eV.inv := by
              apply pullback.hom_ext
              · rw [Category.assoc, pullback.lift_fst]
                apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext; intro x'
                exact (hfst d' x').trans (cartesianMappingSimplexVertexFiberIso_inv_fst_app D (Fin.last (m + 1)) d' x').symm
              · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            exact congrArg (fun k ↦ k.app d x) hpb
          change ((u ≫ (markedVertexFiber s_last).map c).hom ≫ pbLift ≫ eV.hom).app d x = x
          rw [← Category.assoc]
          change eV.hom.app d (((u ≫ (markedVertexFiber s_last).map c).hom ≫ pbLift).app d x) = x
          rw [hBack]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app eV.inv_hom_id d) x
        · apply pullback.hom_ext
          · apply MarkedSSet.hom_ext
            apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
            have h1 : (u ≫ (markedVertexFiber s_last).map c) ≫ fstL = c.left := by
              change (pullback.lift (𝟙 _) _ _ ≫ pullback.lift (pullback.fst _ _ ≫ c.left) _ _) ≫
                pullback.fst _ _ = c.left
              rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
            rw [Category.assoc, h1]
            let x := invM.hom.app d z
            have hx : (eV.inv ≫ pullback.fst _ _).app d x = fstL.hom.app d z := by
              change ((pbLift ≫ (eV.hom ≫ eV.inv)) ≫ pullback.fst _ _).app d z = _
              rw [eV.hom_inv_id, Category.comp_id, pullback.lift_fst]
              rfl
            rw [cartesianMappingSimplexVertexFiberIso_inv_fst_app] at hx
            rw [Category.id_comp]
            change (invM ≫ c.left).hom.app d z = fstL.hom.app d z
            rw [← hx]
            change (cartesianMappingSimplexFinalProductMap D).app d
              (x, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋m + 1⦌ (Fin.last (m + 1)))) = _
            rw [cartesianMappingSimplexFinalProductMap_app]
            refine Sigma.ext (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} _) ?_
            have hgen : ∀ (g : d.unop ⟶ ⦋m + 1⦌) (hg : g = SimplexCategory.const d.unop ⦋m + 1⦌ (Fin.last (m + 1))),
                HEq ((D.map (homOfLE (Fin.le_last (mappingSimplexLastVertex g))).op).app d x) x := by
              intro g hg; subst hg
              have hmap : D.map (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 _ := by
                have : (homOfLE (Fin.le_last (Fin.last (m + 1)))).op = 𝟙 (op (Fin.last (m + 1))) :=
                  Subsingleton.elim _ _
                rw [this, D.map_id]
              exact heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app hmap d) x)
            exact hgen _ (Equiv.apply_symm_apply stdSimplex.objEquiv.{u} _)
          · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
      have hnatc := markedStraighteningFiberComparison_naturality
        (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u}))) s_last c
      have : IsIso (markedStraighteningFiberComparison
          (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u}))) s_last
          ((markedVertexInclusion s_last).obj (MarkedSSet.flat.obj A))) :=
        isIso_markedStraighteningFiberComparison_vertexInclusion s_last
          (coherentRealization_stdSimplex_end_subsingleton (Fin.last (m + 1))) _
      have : IsIso (markedPointStraighteningFunctor.map ((markedVertexFiber s_last).map c)) :=
        inferInstance
      have hR : MarkedSSet.absoluteCartesianEquivalences
          (markedStraighteningFiberComparison (𝟙 _) s_last
            ((markedVertexInclusion s_last).obj (MarkedSSet.flat.obj A)) ≫
            MarkedSimplicialPresheafDiagram.component (St.map c) x_last) :=
        (absoluteCartesianEquivalences_iff_of_iso_left _ _).2 hStc
      rw [← hnatc] at hR
      exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).1 hR
    · -- Case `i = j.castSucc` (`j : Fin (m + 1)`)
      let s_j := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ j.castSucc)
      let x_j := vertexLabel (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u}))) s_j
      -- Step A: `St(markedFlatSimplexLastCoface A m)` at `x_j` is a cofibration AND an
      -- absolute Cartesian equivalence, so its pushout `St(markedMappingSimplexLastCofaceMap D)` at `x_j`
      -- is an absolute Cartesian equivalence!
      have hcof : MarkedSSet.cofibrations
          (MarkedSimplicialPresheafDiagram.component (St.map (markedFlatSimplexLastCoface A m)) x_j) := by
        apply projectiveCofibrations_component_cofibration
        apply coherentMarkedStraightening_map_projectiveCofibration
        change MarkedSSet.cofibrations (markedFlatSimplexLastCoface A m).left
        rw [MarkedSSet.cofibrations_iff]
        change Mono (A ◁ stdSimplex.map δ)
        have hδσ0 : δ ≫ SimplexCategory.σ (Fin.last m) = 𝟙 ⦋m⦌ :=
          SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
        have hδσ : stdSimplex.map δ ≫ stdSimplex.map (SimplexCategory.σ (Fin.last m)) = 𝟙 _ := by
          rw [← stdSimplex.map_comp, hδσ0, CategoryTheory.Functor.map_id stdSimplex ⦋m⦌]
        exact ⟨fun {Z} f g hfg ↦ by
          have h1 := congrArg (· ≫ A ◁ stdSimplex.map (SimplexCategory.σ (Fin.last m))) hfg
          rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, hδσ,
            whiskerLeft_id, Category.comp_id, Category.comp_id] at h1
          exact h1⟩
      have hw : MarkedSSet.absoluteCartesianEquivalences
          (MarkedSimplicialPresheafDiagram.component (St.map (markedFlatSimplexLastCoface A m)) x_j) :=
        retraction_face_straightening_cartesianEquivalence m A j
      have hInr : MarkedSSet.absoluteCartesianEquivalences
          (MarkedSimplicialPresheafDiagram.component (St.map (markedMappingSimplexLastCofaceMap D)) x_j) :=
        absoluteCartesianEquivalence_of_isPushout_of_trivialCofibration (hpoSt j.castSucc) hcof hw
      -- Step B: `markedMappingSimplexLastCofaceMap D` induces an isomorphism on `markedVertexFiber s_j`!
      have : IsIso ((markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D)) := by
        let s₀ := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)
        have hs : s₀ ≫ stdSimplex.map δ = s_j := by
          rw [← stdSimplex.map_comp]
          congr 1; ext k
          change ((Fin.last (m + 1)).succAbove j).val = j.castSucc.val
          rw [congrFun Fin.succAbove_last j]
        let hpb := isPullback_cartesianMappingSimplexMap D δ
        let Z := (markedVertexFiber s_j).obj (markedCartesianMappingSimplexOver D)
        let W := (markedVertexFiber s_j).obj
          ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
            (markedCartesianMappingSimplexOver D'))
        let fstZ := pullback.fst (markedCartesianMappingSimplexOver D).hom (MarkedSSet.sharp.map s_j)
        let sndZ := pullback.snd (markedCartesianMappingSimplexOver D).hom (MarkedSSet.sharp.map s_j)
        let fstW := pullback.fst ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
            (markedCartesianMappingSimplexOver D')).hom (MarkedSSet.sharp.map s_j)
        let sndW := pullback.snd ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
            (markedCartesianMappingSimplexOver D')).hom (MarkedSSet.sharp.map s_j)
        have hcondZ : fstZ.hom ≫ cartesianMappingSimplexProjection D =
            (sndZ.hom ≫ s₀) ≫ stdSimplex.map δ := by
          rw [Category.assoc, hs]
          exact congrArg MarkedSSet.Hom.hom (pullback.condition (f := (markedCartesianMappingSimplexOver D).hom)
            (g := MarkedSSet.sharp.map s_j))
        let lHom : Z.obj ⟶ cartesianMappingSimplex D' := hpb.lift fstZ.hom (sndZ.hom ≫ s₀) hcondZ
        let lM : Z ⟶ markedCartesianMappingSimplex D' :=
          { hom := lHom
            map_mem := fun {e} he ↦ by
              have h1 : (e ≫ fstZ.hom) ∈ cartesianMappingSimplexMarkedEdges D := fstZ.map_mem he
              have h2 : e ≫ lHom ≫ cartesianMappingSimplexMap D δ = e ≫ fstZ.hom := by
                rw [hpb.lift_fst]
              have hbase : (SSet.yonedaEquiv (e ≫ fstZ.hom)).1 =
                  (SSet.yonedaEquiv (e ≫ lHom)).1 ≫ δ := by
                have := congrArg SSet.yonedaEquiv h2
                rw [← Category.assoc, SSet.yonedaEquiv_comp] at this
                exact (Sigma.mk.inj_iff.mp this).1.symm
              change (SSet.yonedaEquiv (e ≫ lHom)).2 ∈
                (D.obj (op (δ.toOrderHom (mappingSimplexLastVertex (SSet.yonedaEquiv (e ≫ lHom)).1)))).degenerate 1
              have hgen : ∀ (g : ⦋1⦌ ⟶ ⦋m + 1⦌) (hg : g = (SSet.yonedaEquiv (e ≫ lHom)).1 ≫ δ)
                  (v : (D.obj (op (mappingSimplexLastVertex g))) _⦋1⦌),
                  v ∈ (D.obj (op (mappingSimplexLastVertex g))).degenerate 1 →
                  HEq (SSet.yonedaEquiv (e ≫ lHom)).2 v →
                  (SSet.yonedaEquiv (e ≫ lHom)).2 ∈
                    (D.obj (op (δ.toOrderHom (mappingSimplexLastVertex (SSet.yonedaEquiv (e ≫ lHom)).1)))).degenerate 1 := by
                intro g hg v hv hq
                subst hg
                rw [eq_of_heq hq]
                exact hv
              have hheq : HEq (SSet.yonedaEquiv (e ≫ lHom)).2 (SSet.yonedaEquiv (e ≫ fstZ.hom)).2 := by
                have := congrArg SSet.yonedaEquiv h2
                rw [← Category.assoc, SSet.yonedaEquiv_comp] at this
                exact (Sigma.mk.inj_iff.mp this).2
              exact hgen _ hbase _ h1 hheq }
        let invF : Z ⟶ W :=
          pullback.lift lM sndZ (MarkedSSet.hom_ext (by
            change lHom ≫ cartesianMappingSimplexProjection D' ≫ stdSimplex.map δ = sndZ.hom ≫ s_j
            rw [← Category.assoc, hpb.lift_snd, Category.assoc, hs]))
        have hmap_fst : (markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D) ≫ fstZ =
            fstW ≫ (markedMappingSimplexLastCofaceMap D).left :=
          pullback.lift_fst _ _ _
        have hmap_snd : (markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D) ≫ sndZ = sndW :=
          MarkedSSet.isTerminalSharpPoint.hom_ext _ _
        have hinv_fst : invF ≫ fstW = lM := pullback.lift_fst _ _ _
        refine ⟨⟨invF, ?_, ?_⟩⟩
        · apply pullback.hom_ext
          · apply MarkedSSet.hom_ext
            apply hpb.hom_ext
            · rw [Category.assoc]
              change ((markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D) ≫ invF ≫ fstW).hom ≫
                  cartesianMappingSimplexMap D δ =
                (𝟙 W ≫ fstW).hom ≫ cartesianMappingSimplexMap D δ
              rw [Category.id_comp, hinv_fst]
              change ((markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D)).hom ≫
                lHom ≫ cartesianMappingSimplexMap D δ = _
              rw [hpb.lift_fst]
              exact congrArg MarkedSSet.Hom.hom hmap_fst
            · rw [Category.assoc]
              have hδσ0 : δ ≫ SimplexCategory.σ (Fin.last m) = 𝟙 ⦋m⦌ :=
                SimplexCategory.δ_comp_σ_succ (i := Fin.last m)
              have hδσ : stdSimplex.map δ ≫ stdSimplex.map (SimplexCategory.σ (Fin.last m)) = 𝟙 _ := by
                rw [← stdSimplex.map_comp, hδσ0, CategoryTheory.Functor.map_id stdSimplex ⦋m⦌]
              have : Mono (stdSimplex.map δ) := ⟨fun {U} f g hfg ↦ by
                have h1 := congrArg (· ≫ stdSimplex.map (SimplexCategory.σ (Fin.last m))) hfg
                rw [Category.assoc, Category.assoc, hδσ, Category.comp_id, Category.comp_id] at h1
                exact h1⟩
              apply (cancel_mono (stdSimplex.map δ)).1
              rw [Category.assoc, Category.assoc]
              change ((markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D) ≫ invF ≫ fstW).hom ≫
                  (cartesianMappingSimplexProjection D' ≫ stdSimplex.map δ) =
                (𝟙 W ≫ fstW).hom ≫ (cartesianMappingSimplexProjection D' ≫ stdSimplex.map δ)
              rw [Category.id_comp, hinv_fst]
              have hcondW := congrArg MarkedSSet.Hom.hom
                (pullback.condition
                  (f := ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
                    (markedCartesianMappingSimplexOver D')).hom)
                  (g := MarkedSSet.sharp.map s_j))
              change ((markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D)).hom ≫
                (lHom ≫ cartesianMappingSimplexProjection D') ≫ stdSimplex.map δ = _
              rw [hpb.lift_snd, Category.assoc, hs, ← Category.assoc]
              change (((markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D) ≫ sndZ).hom) ≫ s_j = _
              rw [hmap_snd]
              exact hcondW.symm
          · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
        · apply pullback.hom_ext
          · apply MarkedSSet.hom_ext
            change (invF ≫ (markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D) ≫ fstZ).hom =
              (𝟙 Z ≫ fstZ).hom
            rw [Category.id_comp, hmap_fst, ← Category.assoc, hinv_fst]
            exact hpb.lift_fst _ _ _
          · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
      -- Step C: Combine via naturality of `ψ_{j.castSucc}` and IH!
      have hIH : MarkedSSet.absoluteCartesianEquivalences
          (markedStraighteningFiberComparison (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u}))) s_j
            ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
              (markedCartesianMappingSimplexOver D'))) :=
        absoluteCartesianEquivalences_fiberComparison_of_overMap_lastCoface j
          (markedCartesianMappingSimplexOver D') (ih D' j)
      have hnat := markedStraighteningFiberComparison_naturality
        (𝟙 (coherentRealization.obj (Δ[m + 1] : SSet.{u}))) s_j
        (markedMappingSimplexLastCofaceMap D)
      have : IsIso (markedPointStraighteningFunctor.map
          ((markedVertexFiber s_j).map (markedMappingSimplexLastCofaceMap D))) := inferInstance
      have hR : MarkedSSet.absoluteCartesianEquivalences
          (markedStraighteningFiberComparison (𝟙 _) s_j
              ((Over.map (MarkedSSet.sharp.map (stdSimplex.map δ))).obj
                (markedCartesianMappingSimplexOver D')) ≫
            MarkedSimplicialPresheafDiagram.component
              (St.map (markedMappingSimplexLastCofaceMap D)) x_j) :=
        MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hIH hInr
      rw [← hnat] at hR
      exact (absoluteCartesianEquivalences_iff_of_iso_left _ _).1 hR

end Lemma3233

end

end HigherToposTheory
