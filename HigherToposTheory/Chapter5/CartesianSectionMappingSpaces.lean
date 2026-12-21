module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter2.RightMappingComparison
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter3.FinalVertexMarkedPrism
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.SimplicialCylinderPrismComparison
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.SectionSpaceGluing

/-!
# Terminal evaluation on mapping spaces of sections

[HTT Lemma 5.5.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=488)
(April 9, 2017, printed pp. 470–471). The right mapping space into a
Cartesian section is computed by evaluation at the terminal vertex. On a
mapping-space boundary lifting problem, adjoining the source face gives a
section boundary whose final parameter vertex is the Cartesian target.
The marked prism lift uses precisely this vertical edge.

## Use in HTT Lemma 5.5.3.16 and Proposition 5.5.3.17

For Lemma 5.5.3.16, the arrow from a section to a Cartesian replacement
evaluates at the identity of their common terminal object. For each
Cartesian test section, both vertical evaluation maps in the naturality
square for precomposition are the comparison of Lemma 5.5.3.15. The bottom
map is precomposition with the identity, so the top map is an isomorphism
in the homotopy category of spaces. This supplies the mapping-space
condition for the localization unit. Proposition 5.5.3.17 uses this
reflectivity for sections over each edge of the base, after restriction to
that edge.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (boundaryLastVertex HasSimplicialHomotopyInverse hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    sectionSpace sectionSpaceHomEquiv toKanHomotopyCategory isIso_toKanHomotopyCategory_map_iff_of_kan)
open HigherToposTheory.PointwiseKanExtension
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CartesianSectionMappingSpaces

noncomputable section

variable {M : SSet.{u}}

local notation "I" => Δ[1]
local notation "P" => Δ[0]

local notation "one" => stdSimplex.obj₀Equiv.symm (1 : Fin 2)
local notation "point" => (SSet.const one : P ⟶ I)
private abbrev toPoint (K : SSet.{u}) : K ⟶ P := stdSimplex.isTerminalObj₀.from K

variable (p : M ⟶ I)

local notation "𝒞" => sectionSpace p (𝟙 I)
local notation "fiber" => pullback p point
local notation "evFiber" => strictFiberSectionEvaluation p one

/-- Evaluation of actual sections at the final vertex of the base interval, in the total space. -/
def terminalEvaluation : 𝒞 ⟶ M :=
  evFiber ≫ pullback.fst p point

private theorem eval_family {K : SSet.{u}} (f : K ⟶ 𝒞) :
    f ≫ terminalEvaluation p = SSet.ι₁ ≫ sectionSpaceParameterFamily p (𝟙 I) f := by
  let F := (sectionSpaceHomEquiv p (𝟙 I) K f).val
  calc
    f ≫ terminalEvaluation p = lift (SSet.const one) (𝟙 K) ≫ F :=
      comp_strictFiberSectionEvaluation_fst p one f
    _ = (SSet.ι₁ ≫ (β_ K I).hom) ≫ F := by
      apply congrArg (· ≫ F)
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, braiding_hom_fst, SSet.ι₁_snd]
      · rw [lift_snd, Category.assoc, braiding_hom_snd, SSet.ι₁_fst]
    _ = _ := by rw [sectionSpaceParameterFamily_eq, Category.assoc]

private theorem hasLift_terminalBoundary (hp : IsCartesianFibration p) (n : ℕ)
    {f : (∂Δ[n + 1] : SSet.{u}) ⟶ 𝒞}
    {g : (Δ[n + 1] : SSet.{u}) ⟶ fiber}
    (sq : CommSq f (boundary (n + 1)).ι evFiber g)
    (hCart : IsCartesianEdge p
      (strictSectionVertexEquiv p (𝟙 I) (f.app (op ⦋0⦌) (boundaryLastVertex n))).val) :
    sq.HasLift := by
  let A := boundary (n + 1)
  let F := sectionSpaceParameterFamily p (𝟙 I) f
  let G := g ≫ pullback.fst p point
  let t := SimplicialCylinderPrismComparison.terminalIn A
  let s := Subcomplex.unionProd.ι₂ A terminalEndpoint
  have pb := SimplicialCylinderPrismComparison.isPushout_terminalPrism A
  have agree : A.ι ≫ G = SSet.ι₁ ≫ F := by
    rw [← Category.assoc, ← sq.w, Category.assoc]
    exact eval_family p f
  let glue := pb.desc G F agree
  have ht : t ≫ glue = G := pb.inl_desc _ _ _
  have hs : s ≫ glue = F := pb.inr_desc _ _ _
  let base := (MarkedSSet.sharpHomEquiv (MarkedSSet.finalVertexMarkedPrism (n + 1)) I).symm
    (snd _ _)
  let markedGlue : (MarkedSSet.finalVertexMarkedPrism (n + 1)).comap
      (terminalPrism (n + 1)).ι ⟶ MarkedSSet.natural p hp :=
    { hom := glue
      map_mem := by
        intro e he
        change e ≫ (terminalPrism (n + 1)).ι =
          MarkedSSet.finalVertexPrismEdge (n + 1) ∨
          (∃ x, SSet.const x = e ≫ (terminalPrism (n + 1)).ι) at he
        rcases he with he | ⟨x, hx⟩
        · let v := lift (SSet.const (boundaryLastVertex.{u} n)) (𝟙 I)
          have hvs : v ≫ s ≫ (terminalPrism (n + 1)).ι =
              MarkedSSet.finalVertexPrismEdge (n + 1) := by
            rw [Subcomplex.unionProd.ι₂_ι]
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc,
                MarkedSSet.finalVertexPrismEdge, lift_fst, SSet.const_comp]
              rfl
            · rw [Category.assoc, whiskerRight_snd, lift_snd,
                MarkedSSet.finalVertexPrismEdge, lift_snd]
          have h : e = v ≫ s :=
            (cancel_mono (terminalPrism (n + 1)).ι).1
              (he.trans (by rw [Category.assoc, hvs]))
          change IsCartesianEdge p (e ≫ glue)
          rw [h, Category.assoc, hs]
          rw [strictSectionVertexEquiv_parameter] at hCart
          exact hCart
        · have hd := MarkedSSet.eq_const_of_comp_eq_const
            (terminalPrism (n + 1)).ι hx.symm
          change IsCartesianEdge p (e ≫ glue)
          rw [hd, SSet.const_comp]
          exact hp.isCartesianEdge_const _ }
  let markedSq : CommSq markedGlue (MarkedSSet.finalVertexMarkedPrismInclusion (n + 1))
      (MarkedSSet.naturalHom p hp) base := ⟨by
    apply MarkedSSet.hom_ext
    change glue ≫ p = (terminalPrism (n + 1)).ι ≫ snd _ _
    apply pb.hom_ext
    · rw [← Category.assoc, ht, ← Category.assoc,
        SimplicialCylinderPrismComparison.terminalIn_ι, SSet.ι₁_snd]
      simp only [G, Category.assoc, pullback.condition]
      rw [← Category.assoc g]
      have hg : g ≫ pullback.snd p point = toPoint (Δ[n + 1] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hg, SSet.comp_const]
    · rw [← Category.assoc, hs, ← Category.assoc, Subcomplex.unionProd.ι₂_ι,
        whiskerRight_snd, sectionSpaceParameterFamily_base, Category.comp_id]⟩
  obtain ⟨l⟩ := ((MarkedSSet.rlp_markedAnodyne_naturalHom hp) _
    (MarkedSSet.markedAnodyne_finalVertexMarkedPrismInclusion (n + 1))).sq_hasLift markedSq
      |>.exists_lift
  let k : (Δ[n + 1] : SSet.{u}) ⊗ I ⟶ M := l.l.hom
  have hbase : k ≫ p = snd _ _ := congrArg MarkedSSet.Hom.hom l.fac_right
  have hboundary : (terminalPrism (n + 1)).ι ≫ k = glue :=
    congrArg MarkedSSet.Hom.hom l.fac_left
  let liftFamily : {a : I ⊗ Δ[n + 1] ⟶ M // a ≫ p = fst I Δ[n + 1] ≫ 𝟙 I} :=
    ⟨(β_ (Δ[n + 1] : SSet.{u}) I).inv ≫ k, by
      rw [Category.assoc, hbase, braiding_inv_snd, Category.comp_id]⟩
  let L := (sectionSpaceHomEquiv p (𝟙 I) Δ[n + 1]).symm liftFamily
  have hL : sectionSpaceParameterFamily p (𝟙 I) L = k := by
    rw [sectionSpaceParameterFamily_eq, Equiv.apply_symm_apply]
    exact Iso.hom_inv_id_assoc _ _
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · apply sectionSpace_hom_ext
    apply (cancel_epi (β_ (∂Δ[n + 1] : SSet.{u}) I).hom).1
    have hside : sectionSpaceParameterFamily p (𝟙 I) (A.ι ≫ L) = F := by
      rw [sectionSpaceParameterFamily_parameter, hL, ← Subcomplex.unionProd.ι₂_ι A terminalEndpoint,
        Category.assoc, hboundary, hs]
    simpa only [F, sectionSpaceParameterFamily_eq] using hside
  · apply pullback.hom_ext
    · change (L ≫ evFiber) ≫ pullback.fst p point = G
      rw [Category.assoc, ← terminalEvaluation, eval_family, hL,
        ← SimplicialCylinderPrismComparison.terminalIn_ι A, Category.assoc, hboundary, ht]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem joinApex_boundary (n : ℕ)
    (a : simplicialJoin (∂Δ[n] : SSet.{u}) P ⟶ ∂Δ[n + 1])
    (ha : a ≫ (boundary (n + 1)).ι =
      simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 P) ≫ (simplicialJoinStdIso n 0).hom) :
    simplicialJoinInr (∂Δ[n] : SSet.{u}) P ≫ a = SSet.const (boundaryLastVertex n) := by
  apply (cancel_mono (boundary (n + 1)).ι).1
  rw [Category.assoc, ha, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    simplicialJoinStdIso_inr, SSet.const_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply stdSimplex.ext
  intro i
  change (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom i = Fin.last (n + 1)
  rw [AugmentedSimplexCategory.inr'_eval]
  apply Fin.ext
  simp

/-- Terminal evaluation into the strict fiber lifts on right mapping spaces
against every boundary when the target section is Cartesian. -/
theorem trivialKanFibrations_rightMappingSpaceMap_terminalFiber
    (hp : IsCartesianFibration p) (x y : 𝒞 _⦋0⦌)
    (hy : IsCartesianEdge p (strictSectionVertexEquiv p (𝟙 I) y).val) :
    trivialKanFibrations (rightMappingSpaceMap evFiber x y) := by
  apply (trivialKanFibrations_iff _).2
  intro n
  constructor
  intro f g sq
  let j := (boundary n).ι
  let X := (evFiber).app (op ⦋0⦌) x
  let Y := (evFiber).app (op ⦋0⦌) y
  let F := rightMappingSpaceHomEquiv (∂Δ[n] : SSet.{u}) x y f
  let H := rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) X Y g
  let e := simplicialJoinStdIso.{u} n 0
  obtain ⟨a, b, pb, ha, hb, _⟩ := exists_rightMappingBoundaryPushout.{u} n
  have hfg : simplicialJoinBifunctor.map (j ×ₘ 𝟙 P) ≫ H.val = F.val ≫ evFiber := by
    have h := congrArg (fun q ↦ (rightMappingSpaceHomEquiv (∂Δ[n] : SSet.{u}) X Y q).val) sq.w
    rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_naturality] at h
    exact h.symm
  let f' : (∂Δ[n + 1] : SSet.{u}) ⟶ 𝒞 := pb.desc F.val (SSet.const x)
    (F.property.1.trans (SSet.comp_const _ _).symm)
  let g' : (Δ[n + 1] : SSet.{u}) ⟶ fiber := e.inv ≫ H.val
  have hfa : a ≫ f' = F.val := pb.inl_desc _ _ _
  have hfb : b ≫ f' = SSet.const x := pb.inr_desc _ _ _
  let sq' : CommSq f' (boundary (n + 1)).ι evFiber g' := ⟨by
    apply pb.hom_ext
    · rw [← Category.assoc, hfa, ← Category.assoc, ha]
      change F.val ≫ evFiber = (_ ≫ e.hom) ≫ e.inv ≫ H.val
      rw [Category.assoc, Iso.hom_inv_id_assoc, hfg]
    · rw [← Category.assoc, hfb, SSet.const_comp, ← Category.assoc, hb]
      change SSet.const X = (_ ≫ e.hom) ≫ e.inv ≫ H.val
      rw [Category.assoc, Iso.hom_inv_id_assoc, H.property.1]⟩
  have hlast : f'.app (op ⦋0⦌) (boundaryLastVertex n) = y := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      ← joinApex_boundary n a ha, Category.assoc, hfa]
    exact F.property.2
  obtain ⟨l⟩ := (hasLift_terminalBoundary p hp n sq' (hlast.symm ▸ hy)).exists_lift
  let L := e.hom ≫ l.l
  have hLf : simplicialJoinBifunctor.map (j ×ₘ 𝟙 P) ≫ L = F.val := by
    rw [← Category.assoc, ← ha, Category.assoc, l.fac_left, hfa]
  have hLx : simplicialJoinInl (Δ[n] : SSet.{u}) P ≫ L = SSet.const x := by
    rw [← Category.assoc, ← hb, Category.assoc, l.fac_left, hfb]
  have hLy : simplicialJoinInr (Δ[n] : SSet.{u}) P ≫ L = SSet.const y := by
    rw [← Category.id_comp (simplicialJoinInr (Δ[n] : SSet.{u}) P),
      ← simplicialJoinInr_naturality j, Category.assoc, hLf, F.property.2]
  let lift := (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y).symm ⟨L, hLx, hLy⟩
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · apply (rightMappingSpaceHomEquiv (∂Δ[n] : SSet.{u}) x y).injective
    apply Subtype.ext
    rw [rightMappingSpaceHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hLf
  · apply (rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) X Y).injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv, Equiv.apply_symm_apply]
    change (e.hom ≫ l.l) ≫ evFiber = H.val
    rw [Category.assoc, l.fac_right]
    exact e.hom_inv_id_assoc H.val

/-- The endpoint of an actual section is its value at the final vertex of the base. -/
theorem terminalEvaluation_vertex (x : 𝒞 _⦋0⦌) :
    SSet.const ((terminalEvaluation p).app (op ⦋0⦌) x) =
      point ≫ (strictSectionVertexEquiv p (𝟙 I) x).val := by
  rw [← SSet.const_comp, eval_family]
  let v := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
  have h := strictSectionVertexEquiv_parameter p (𝟙 I) (SSet.const x : P ⟶ 𝒞) v
  have hv : (SSet.const x : P ⟶ 𝒞).app (op ⦋0⦌) v = x := SSet.yonedaEquiv_const x
  rw [hv] at h
  rw [h, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [SSet.ι₁_fst, Category.assoc, lift_fst, SSet.comp_const]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [SSet.ι₁_snd, Category.assoc, lift_snd, Category.comp_id]

private theorem fiber_vertex (v : fiber _⦋0⦌) :
    SSet.const ((pullback.fst p point).app (op ⦋0⦌) v) ≫ p = point := by
  rw [← SSet.const_comp, Category.assoc, pullback.condition, ← Category.assoc]
  exact (congrArg (· ≫ point) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 P))).trans
    (Category.id_comp _)

/-- Inclusion of the strict terminal fiber gives an isomorphism on the actual
right mapping spaces, with both vertices given by the inclusion. -/
theorem isIso_rightMappingSpaceMap_terminalFiberInclusion (x y : fiber _⦋0⦌) :
    IsIso (rightMappingSpaceMap (pullback.fst p point) x y) := by
  let i := pullback.fst p point
  let z : P ⟶ M := SSet.const (i.app (op ⦋0⦌) x)
  let r : P ⟶ M := SSet.const (i.app (op ⦋0⦌) y)
  have hz : z ≫ p = point := fiber_vertex p x
  have hr : r ≫ p = point := fiber_vertex p y
  let v : P ⟶ simplicialOvercategoryFiber point (z ≫ p) :=
    (simplicialOvercategoryFiberHomEquiv point (z ≫ p) P).symm
      ⟨toPoint _ ≫ point, by
        constructor
        · rw [← Category.assoc, hz]
          exact congrArg (· ≫ point) (stdSimplex.isTerminalObj₀.hom_ext _ _)
        · rw [← Category.assoc]
          exact congrArg (· ≫ point) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 P))⟩
  let : IsIso v := isIso_of_isTerminal stdSimplex.isTerminalObj₀
    (isTerminalSimplicialOvercategoryFiberStdSimplex point (z ≫ p) (by rw [hz])) v
  have eq : 𝟙 P ≫ r ≫ p = point := by rw [Category.id_comp, hr]
  have pb := isPullback_rightMappingSpaceMap_strictFiber p (isPullback_strictFiber p point)
    eq v (by simp only [v, Equiv.apply_symm_apply]) x y
    (show SSet.const (i.app (op ⦋0⦌) x) = z from rfl)
    (show SSet.const (i.app (op ⦋0⦌) y) = r from rfl)
  let := pb.isIso_fst_of_isIso
  exact IsIso.of_isIso_comp_right _ (simplicialOvercategoryFiberCongr rfl rfl).hom

private theorem rightMappingSpaceMap_comp {C D E : SSet.{u}} (a : C ⟶ D) (b : D ⟶ E)
    (x y : C _⦋0⦌) :
    rightMappingSpaceMap (a ≫ b) x y = rightMappingSpaceMap a x y ≫
      rightMappingSpaceMap b (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  have h := rightMappingSpaceMap_homEquiv a x y (𝟙 (rightMappingSpace x y))
  rw [Category.id_comp] at h
  rw [← Category.id_comp (rightMappingSpaceMap (a ≫ b) x y), rightMappingSpaceMap_homEquiv]
  let ax := a.app (op ⦋0⦌) x
  let ay := a.app (op ⦋0⦌) y
  change _ = (rightMappingSpaceHomEquiv _ (b.app (op ⦋0⦌) ax) (b.app (op ⦋0⦌) ay)
    (rightMappingSpaceMap a x y ≫ rightMappingSpaceMap b ax ay)).val
  rw [rightMappingSpaceMap_homEquiv, h, Category.assoc]

/-- Terminal evaluation into the total space is a trivial Kan fibration on the
actual right mapping spaces into a Cartesian section. -/
theorem trivialKanFibrations_rightMappingSpaceMap_terminalEvaluation
    (hp : IsCartesianFibration p) (x y : 𝒞 _⦋0⦌)
    (hy : IsCartesianEdge p (strictSectionVertexEquiv p (𝟙 I) y).val) :
    trivialKanFibrations (rightMappingSpaceMap (terminalEvaluation p) x y) := by
  rw [terminalEvaluation, rightMappingSpaceMap_comp]
  let X := (evFiber).app (op ⦋0⦌) x
  let Y := (evFiber).app (op ⦋0⦌) y
  let : IsIso (rightMappingSpaceMap (pullback.fst p point) X Y) :=
    isIso_rightMappingSpaceMap_terminalFiberInclusion p X Y
  exact trivialKanFibrations.comp_mem (rightMappingSpaceMap evFiber x y)
    (rightMappingSpaceMap (pullback.fst p point) X Y)
    (trivialKanFibrations_rightMappingSpaceMap_terminalFiber p hp x y hy)
    (trivialKanFibrations.of_isIso _)

/-- HTT Lemma 5.5.3.15. For any section `x` and Cartesian section `y`,
the actual evaluation map on right mapping spaces has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_terminalEvaluation
    (hp : IsCartesianFibration p) (x y : 𝒞 _⦋0⦌)
    (hy : IsCartesianEdge p (strictSectionVertexEquiv p (𝟙 I) y).val) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (terminalEvaluation p) x y) := by
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact trivialKanFibrations_rightMappingSpaceMap_terminalEvaluation p hp x y hy

/-- In the homotopy category of spaces, the literal evaluation comparison
represents an isomorphism between the right mapping spaces of the two quasicategories. -/
theorem isIso_toKanHomotopyCategory_map_terminalEvaluation
    (hp : IsCartesianFibration p) (x y : 𝒞 _⦋0⦌)
    (hy : IsCartesianEdge p (strictSectionVertexEquiv p (𝟙 I) y).val) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap (terminalEvaluation p) x y)) := by
  let : InnerFibration p := hp.innerFibration
  let : M.Quasicategory := quasicategory_of_innerFibration p
  let : (𝒞).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 I)
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let := rightMappingSpace_kanComplex
    ((terminalEvaluation p).app (op ⦋0⦌) x) ((terminalEvaluation p).app (op ⦋0⦌) y)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceMap_terminalEvaluation p hp x y hy)

end

end HigherToposTheory.CartesianSectionMappingSpaces
