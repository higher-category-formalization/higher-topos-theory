module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexStraightening
public import HigherToposTheory.Chapter3.MarkedCartesianModel
public import HigherToposTheory.Chapter3.MarkedProjectiveEnrichedModel
public import HigherToposTheory.Chapter3.MarkedStraighteningQuillen
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
import HigherToposTheory.Chapter3.FlatMarkingQuillenEquivalence
import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import HigherToposTheory.Chapter3.MarkedAnodyneReplacement
import HigherToposTheory.Chapter3.MarkedLimits
import all HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite

/-!
# Straightening over a standard simplex is a Quillen equivalence

HTT Proposition 3.2.3.4 (April 9, 2017, printed pp. 190–191,
[PDF pp. 208–209](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=208)).

For every `n : ℕ`, the marked coherent straightening-unstraightening adjunction
`coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))`
between the Cartesian model structure on `MarkedSSetOver (Δ[n] : SSet.{u})` and the
projective model structure on
`MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))`
is a Quillen equivalence.
-/

universe u

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory

public section

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Fiber identification for Cartesian mapping simplices and fibrant objects -/

section FiberHelpers

private theorem eqToHom_marked_hom {X Y : MarkedSSet.{u}} (h : X = Y) (hobj : X.obj = Y.obj) :
    (eqToHom h).hom = eqToHom hobj := by
  subst h
  rfl

private theorem mem_marked_of_eq_rfl {X Y : MarkedSSet.{u}} (h : X = Y) (hobj : X.obj = Y.obj)
    {e : (Δ[1] : SSet.{u}) ⟶ X.obj} (he : e ∈ X.marked) :
    e ≫ eqToHom hobj ∈ Y.marked := by
  subst h
  simpa only [eqToHom_refl, Category.comp_id] using he

private theorem yonedaEquiv_const_one {X : SSet.{u}} (v : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) = X.σ (0 : Fin 1) v := by
  have h : (SSet.const v : (Δ[1] : SSet.{u}) ⟶ X) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm v := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rfl

/-- For any diagram `D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}` and any vertex `i : Fin (n + 1)`,
the strict marked vertex fiber of `M^♮(D)` over `i` is canonically isomorphic to
`MarkedSSet.flat.obj (D.obj (op i))`. -/
private noncomputable def markedMappingSimplexVertexFiberIso {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :
    (markedVertexFiber (cartesianMappingSimplexVertexMap.{u} i)).obj
        (markedCartesianMappingSimplexOver D) ≅
      MarkedSSet.flat.obj (D.obj (op i)) := by
  let s := cartesianMappingSimplexVertexMap.{u} i
  let F := (markedVertexFiber s).obj (markedCartesianMappingSimplexOver D)
  let fstL := pullback.fst (markedCartesianMappingSimplexOver D).hom (MarkedSSet.sharp.map s)
  let sndL := pullback.snd (markedCartesianMappingSimplexOver D).hom (MarkedSSet.sharp.map s)
  let pbLift : F.obj ⟶ pullback (cartesianMappingSimplexProjection D) s :=
    pullback.lift fstL.hom sndL.hom
      (congrArg MarkedSSet.Hom.hom (pullback.condition
        (f := (markedCartesianMappingSimplexOver D).hom) (g := MarkedSSet.sharp.map s)))
  let eV := cartesianMappingSimplexVertexFiberIso D i
  let homM : F ⟶ MarkedSSet.flat.obj (D.obj (op i)) :=
    { hom := pbLift ≫ eV.hom
      map_mem := fun {e} he ↦ by
        have he1 : (e ≫ fstL.hom) ∈ cartesianMappingSimplexMarkedEdges D := fstL.map_mem he
        let w := SSet.yonedaEquiv (e ≫ fstL.hom)
        have hw : w.2 ∈ (D.obj (op (mappingSimplexLastVertex w.1))).degenerate 1 := he1
        have hbase : w.1 = SimplexCategory.const ⦋1⦌ ⦋n⦌ i := by
          have hcond := congrArg (fun k ↦ SSet.yonedaEquiv (e ≫ k.hom))
            (pullback.condition (f := (markedCartesianMappingSimplexOver D).hom)
              (g := MarkedSSet.sharp.map s))
          rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom, ← Category.assoc, ← Category.assoc] at hcond
          have h1 : stdSimplex.objEquiv (SSet.yonedaEquiv
              (e ≫ fstL.hom ≫ cartesianMappingSimplexProjection D)) = w.1 := by
            rw [← Category.assoc, SSet.yonedaEquiv_comp]
            exact Equiv.apply_symm_apply stdSimplex.objEquiv.{u} w.1
          have h2 : stdSimplex.objEquiv (SSet.yonedaEquiv (e ≫ sndL.hom ≫ s)) =
              SimplexCategory.const ⦋1⦌ ⦋n⦌ i := by
            have htriv : e ≫ sndL.hom = stdSimplex.isTerminalObj₀.from Δ[1] :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [← Category.assoc, htriv]
            have hcs : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ s =
                stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋n⦌ i) := by
              have h0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
                  stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
                stdSimplex.isTerminalObj₀.hom_ext _ _
              rw [h0, ← stdSimplex.map_comp]
              rfl
            rw [hcs, SSet.yonedaEquiv_map, Equiv.apply_symm_apply]
          rw [← h1]
          exact (congrArg stdSimplex.objEquiv hcond).trans h2
        have hval : SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom)) ∈ (D.obj (op i)).degenerate 1 := by
          have hinv : (eV.inv ≫ pullback.fst _ _).app (op ⦋1⦌)
              (SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom))) = w := by
            rw [SSet.yonedaEquiv_comp]
            change (pbLift ≫ (eV.hom ≫ eV.inv) ≫ pullback.fst _ _).app (op ⦋1⦌)
              (SSet.yonedaEquiv e) = w
            rw [eV.hom_inv_id, Category.id_comp, pullback.lift_fst]
            exact (SSet.yonedaEquiv_comp e fstL.hom).symm
          rw [cartesianMappingSimplexVertexFiberIso_inv_fst_app] at hinv
          have hgen : ∀ (g : ⦋1⦌ ⟶ ⦋n⦌) (hg : g = SimplexCategory.const ⦋1⦌ ⦋n⦌ i)
              (v : (D.obj (op (mappingSimplexLastVertex g))) _⦋1⦌),
              v ∈ (D.obj (op (mappingSimplexLastVertex g))).degenerate 1 →
              HEq (SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom))) v →
              SSet.yonedaEquiv (e ≫ (pbLift ≫ eV.hom)) ∈ (D.obj (op i)).degenerate 1 := by
            intro g hg v hv hq
            subst hg
            rw [eq_of_heq hq]
            exact hv
          exact hgen w.1 hbase w.2 hw (Sigma.mk.inj_iff.mp hinv).2
        simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hval
        obtain ⟨k₀, v, hv⟩ := hval
        have hk₀ : k₀ = 0 := Fin.eq_zero k₀
        subst hk₀
        refine ⟨v, SSet.yonedaEquiv.injective ?_⟩
        rw [yonedaEquiv_const_one]
        exact hv }
  let invFst : MarkedSSet.flat.obj (D.obj (op i)) ⟶ markedCartesianMappingSimplex D :=
    { hom := eV.inv ≫ pullback.fst (cartesianMappingSimplexProjection D) s
      map_mem := fun {e} he ↦ by
        obtain ⟨v, rfl⟩ := he
        rw [SSet.const_comp]
        exact MarkedSSet.const_mem _ _ }
  let invM : MarkedSSet.flat.obj (D.obj (op i)) ⟶ F :=
    pullback.lift invFst (MarkedSSet.isTerminalSharpPoint.from _) (MarkedSSet.hom_ext (by
      change (eV.inv ≫ pullback.fst (cartesianMappingSimplexProjection D) s) ≫
          cartesianMappingSimplexProjection D =
        stdSimplex.isTerminalObj₀.from _ ≫ s
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ s) (stdSimplex.isTerminalObj₀.hom_ext _ _)))
  exact
    { hom := homM
      inv := invM
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.id_comp, pullback.lift_fst]
          apply MarkedSSet.hom_ext
          change (pbLift ≫ eV.hom) ≫ (eV.inv ≫ pullback.fst _ _) = fstL.hom
          rw [Category.assoc, ← Category.assoc eV.hom, eV.hom_inv_id, Category.id_comp,
            pullback.lift_fst]
        · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
      inv_hom_id := by
        apply MarkedSSet.hom_ext
        change (invM.hom ≫ pbLift) ≫ eV.hom = 𝟙 _
        have hpb : invM.hom ≫ pbLift = eV.inv := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            exact congrArg MarkedSSet.Hom.hom (pullback.lift_fst invFst _ _)
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hpb, eV.inv_hom_id] }

private theorem markedMappingSimplexVertexFiberIso_inv_comp_fst {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (i : Fin (n + 1)) :
    (markedMappingSimplexVertexFiberIso D i).inv.hom ≫
        (pullback.fst (markedCartesianMappingSimplexOver D).hom
          (MarkedSSet.sharp.map (cartesianMappingSimplexVertexMap.{u} i))).hom =
      (cartesianMappingSimplexVertexFiberIso D i).inv ≫
        pullback.fst (cartesianMappingSimplexProjection D) (cartesianMappingSimplexVertexMap.{u} i) := by
  dsimp only [markedMappingSimplexVertexFiberIso]
  rw [← MarkedSSet.comp_hom, pullback.lift_fst]

/-- If `Y : MarkedSSetOver S` lifts against all marked anodyne maps, then its strict fiber
over a vertex `s : Δ[0] ⟶ S` lifts against all marked anodyne maps over `Δ[0]♯`. -/
private theorem rlp_markedAnodyne_vertexFiber {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S)
    {Y : MarkedSSetOver S} (hY : MarkedSSet.markedAnodyne.rlp Y.hom) :
    MarkedSSet.markedAnodyne.rlp
      (MarkedSSet.overPointFunctor.obj ((markedVertexFiber s).obj Y)).hom := by
  have hSnd : MarkedSSet.markedAnodyne.rlp
      (pullback.snd Y.hom (MarkedSSet.sharp.map s)) :=
    (MorphismProperty.rlp_isStableUnderBaseChange MarkedSSet.markedAnodyne).of_isPullback
      (IsPullback.of_hasPullback Y.hom (MarkedSSet.sharp.map s)) hY
  have heq : (MarkedSSet.overPointFunctor.obj ((markedVertexFiber s).obj Y)).hom =
      pullback.snd Y.hom (MarkedSSet.sharp.map s) :=
    MarkedSSet.isTerminalSharpPoint.hom_ext _ _
  rw [heq]
  exact hSnd

/-- If a morphism `j : M^♮(D) ⟶ Y` into a marked-anodyne-fibrant object `Y` over `Δ[n]`
induces an absolute Cartesian equivalence on the strict marked fiber over vertex `i`, then
the unmarked fiber comparison `cartesianMappingSimplexFiberComparison` at `i` is a
categorical equivalence. -/
private theorem categoricalEquivalence_fiberComparison_of_vertexFiber_cartesianEquivalence
    {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) {Y : MarkedSSetOver (Δ[n] : SSet.{u})}
    (hY : MarkedSSet.markedAnodyne.rlp Y.hom) (j : markedCartesianMappingSimplexOver D ⟶ Y)
    (i : Fin (n + 1))
    (hj : MarkedSSet.absoluteCartesianEquivalences
      ((markedVertexFiber (cartesianMappingSimplexVertexMap.{u} i)).map j)) :
    SSet.categoricalEquivalences
      (cartesianMappingSimplexFiberComparison D Y.hom.hom j.left.hom
        (congrArg MarkedSSet.Hom.hom (Over.w j)) i) := by
  let s := cartesianMappingSimplexVertexMap.{u} i
  let F := (markedVertexFiber s).obj Y
  have hrlp := rlp_markedAnodyne_vertexFiber s hY
  let pF : F.obj ⟶ (Δ[0] : SSet.{u}) := (MarkedSSet.overPointFunctor.obj F).hom.hom
  obtain ⟨hpF, hmF⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural F pF).1 hrlp
  let eFib := markedMappingSimplexVertexFiberIso D i
  let eNat : MarkedSSet.overPointFunctor.obj F ≅
      MarkedSSetOver.mk (MarkedSSet.natural pF hpF) pF :=
    Over.isoMk (eqToIso hmF) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  let g : MarkedSSet.flat.obj (D.obj (op i)) ⟶ F :=
    eFib.inv ≫ (markedVertexFiber s).map j
  have hg_abs : MarkedSSet.absoluteCartesianEquivalences g :=
    MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso
        (MarkedSSet.overPointFunctor.map eFib.inv)) hj
  let gOver : MarkedSSetOver.mk (MarkedSSet.flat.obj (D.obj (op i)))
        (stdSimplex.isTerminalObj₀.from (D.obj (op i))) ⟶
      MarkedSSetOver.mk (MarkedSSet.natural pF hpF) pF :=
    Over.homMk (g ≫ (eqToIso hmF).hom) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  have hgOver_cart : MarkedSSet.IsCartesianEquivalence gOver := by
    let eDom : MarkedSSetOver.mk (MarkedSSet.flat.obj (D.obj (op i)))
          (stdSimplex.isTerminalObj₀.from (D.obj (op i))) ≅
        MarkedSSet.overPointFunctor.obj (MarkedSSet.flat.obj (D.obj (op i))) :=
      Over.isoMk (Iso.refl _) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    have hfac : gOver = eDom.hom ≫ MarkedSSet.overPointFunctor.map g ≫ eNat.hom := by
      apply Over.OverMorphism.ext
      change g ≫ (eqToIso hmF).hom = 𝟙 _ ≫ g ≫ (eqToIso hmF).hom
      rw [Category.id_comp]
    rw [hfac]
    exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eDom.hom)
      ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hg_abs
        (MarkedSSet.isCartesianEquivalence_of_isIso eNat.hom))
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let fSlice : Over.mk (stdSimplex.isTerminalObj₀.from (D.obj (op i))) ⟶ Over.mk pF :=
    Over.homMk g.hom (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hmate : ((MarkedSSet.flatOverAdjunction (Δ[0] : SSet.{u})).homEquiv
      (Over.mk (stdSimplex.isTerminalObj₀.from (D.obj (op i))))
      (MarkedSSetOver.mk (MarkedSSet.natural pF hpF) pF)).symm fSlice = gOver := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    have heqHom : (eqToIso hmF).hom.hom = 𝟙 F.obj :=
      eqToHom_marked_hom hmF rfl
    change fSlice.left = g.hom ≫ (eqToIso hmF).hom.hom
    rw [heqHom, Category.comp_id]
    rfl
  have hg_cat : SSet.categoricalEquivalences g.hom :=
    (MarkedSSet.flatOver_mate_iff_of_natural hpF fSlice).1 (hmate.symm ▸ hgOver_cart)
  -- Compare `g.hom` with `cartesianMappingSimplexFiberComparison` via `MarkedSSet.forget` pullback iso
  let pbIso := ((IsPullback.of_hasPullback Y.hom (MarkedSSet.sharp.map s)).map
    MarkedSSet.forget).isoPullback
  have hcomp : g.hom ≫ pbIso.hom =
      cartesianMappingSimplexFiberComparison D Y.hom.hom j.left.hom
        (congrArg MarkedSSet.Hom.hom (Over.w j)) i := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      have hfst : pbIso.hom ≫
          pullback.fst (MarkedSSet.forget.map Y.hom)
            (MarkedSSet.forget.map (MarkedSSet.sharp.map s)) =
          (pullback.fst Y.hom (MarkedSSet.sharp.map s)).hom :=
        IsPullback.isoPullback_hom_fst _
      rw [hfst]
      have hlift : (markedVertexFiber s).map j ≫ pullback.fst Y.hom (MarkedSSet.sharp.map s) =
          pullback.fst (markedCartesianMappingSimplexOver D).hom (MarkedSSet.sharp.map s) ≫ j.left :=
        pullback.lift_fst _ _ _
      change (eFib.inv.hom ≫ ((markedVertexFiber s).map j).hom) ≫
          (pullback.fst Y.hom (MarkedSSet.sharp.map s)).hom = _
      rw [Category.assoc, ← MarkedSSet.comp_hom, hlift, MarkedSSet.comp_hom,
        ← Category.assoc, markedMappingSimplexVertexFiberIso_inv_comp_fst, Category.assoc]
      exact (cartesianMappingSimplexFiberComparison_fst D Y.hom.hom j.left.hom _ i).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hcomp]
  exact SSet.categoricalEquivalences.comp_mem _ _ hg_cat
    (SSet.categoricalEquivalences.of_isIso pbIso.hom)

end FiberHelpers

/-! ## Section 2: Mate equivalence on mapping simplices and arbitrary objects over `Δ[n]` -/

section MateEquivalence

private theorem isEssentiallySurjective_id (B : SmallSimplicialCategory.{u}) :
    SimplicialFunctor.IsEssentiallySurjective (𝟙 B) := by
  refine ⟨fun x ↦ ⟨x, ⟨eqToIso ?_⟩⟩⟩
  rfl

/-- Direction `(⇐)` on a Cartesian mapping simplex `M^♮(D)`: if `a : St⁺(M^♮(D)) ⟶ F`
is an objectwise Cartesian equivalence into a projectively fibrant diagram `F`, then its
transpose `j : M^♮(D) ⟶ Un⁺(F)` is a Cartesian equivalence over `Δ[n]`. -/
private theorem isCartesianEquivalence_mate_mappingSimplex {n : ℕ}
    (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})
    {F : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
    (hF : F.IsProjectivelyFibrant)
    (a : (coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))).obj
        (markedCartesianMappingSimplexOver D) ⟶ F)
    (ha : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences _ a) :
    MarkedSSet.IsCartesianEquivalence
      ((coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))).homEquiv
        (markedCartesianMappingSimplexOver D) F a) := by
  let φ := 𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))
  let j := (coherentMarkedStraighteningAdjunction φ).homEquiv (markedCartesianMappingSimplexOver D) F a
  have hU_rlp : MarkedSSet.markedAnodyne.rlp
      ((coherentMarkedUnstraighteningFunctor φ).obj F).hom :=
    rlp_markedAnodyne_coherentMarkedUnstraightening φ hF
  let r := ((coherentMarkedUnstraighteningFunctor φ).obj F).hom.hom
  obtain ⟨hr, hm⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural
    ((coherentMarkedUnstraighteningFunctor φ).obj F).left r).1 hU_rlp
  -- Obtain the absolute model structure for HTT Lemma 3.2.3.1
  obtain ⟨MM, hMC, hMW, hMF, hQ, hEquiv⟩ := exists_quillenEquivalence_markedPointStraightening.{u}
  let : ModelCategory MarkedSSet.{u} := MM
  have hCrit := hQ.left_isEquivalence_iff_criterion.1 hEquiv
  -- Verify `IsCartesianMappingSimplexQuasiEquivalence D r j.left.hom`
  have hq : IsCartesianMappingSimplexQuasiEquivalence D r j.left.hom := by
    refine ⟨(isCartesianFibration_iff_shared r).1 hr, congrArg MarkedSSet.Hom.hom (Over.w j), ?_, ?_⟩
    · intro e he
      have hm1 : e ≫ j.left.hom ∈ ((coherentMarkedUnstraighteningFunctor φ).obj F).left.marked :=
        j.left.map_mem he
      have hm2 : e ≫ j.left.hom ∈ (MarkedSSet.natural r hr).marked := by
        have h := mem_marked_of_eq_rfl hm rfl hm1
        simpa only [eqToHom_refl, Category.comp_id] using h
      exact (MarkedSSet.mem_natural_marked_iff hr _).1 hm2
    · intro i
      let s := cartesianMappingSimplexVertexMap.{u} i
      apply categoricalEquivalence_fiberComparison_of_vertexFiber_cartesianEquivalence D hU_rlp j i
      -- Use HTT Lemma 3.2.3.3 + mate compatibility + HTT Lemma 3.2.3.1
      have hψ : MarkedSSet.absoluteCartesianEquivalences
          (markedStraighteningFiberComparison φ s (markedCartesianMappingSimplexOver D)) :=
        markedStraighteningFiberComparison_mappingSimplex_cartesianEquivalence n D i
      have ha_i : MarkedSSet.absoluteCartesianEquivalences
          (MarkedSimplicialPresheafDiagram.component a (vertexLabel φ s)) :=
        ha (vertexLabel φ s)
      have hcomp : MarkedSSet.absoluteCartesianEquivalences
          (markedStraighteningFiberComparison φ s (markedCartesianMappingSimplexOver D) ≫
            MarkedSimplicialPresheafDiagram.component a (vertexLabel φ s)) :=
        MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ hψ ha_i
      rw [← markedPointStraighteningAdjunction_symm_fiberMap φ s
        (markedCartesianMappingSimplexOver D) F a] at hcomp
      have : IsCofibrant ((markedVertexFiber s).obj (markedCartesianMappingSimplexOver D)) := by
        rw [isCofibrant_iff, cofibration_iff, hMC, MarkedSSet.cofibrations_iff]
        let A := (markedVertexFiber s).obj (markedCartesianMappingSimplexOver D)
        have hinit : IsInitial (⊥_ MarkedSSet.{u}).obj :=
          initialIsInitial.isInitialObj MarkedSSet.forget _
        let e0 : (⊥_ MarkedSSet.{u}).obj ≅ ⊥_ SSet.{u} :=
          hinit.uniqueUpToIso initialIsInitial
        have hfac : (initial.to A).hom = e0.hom ≫ initial.to A.obj :=
          hinit.hom_ext _ _
        rw [hfac]
        exact mono_comp e0.hom (initial.to A.obj)
      have : IsFibrant (F.value (vertexLabel φ s)) := by
        rw [isFibrant_iff, fibration_iff, hMF]
        have hcomm : (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences) =
            (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations) := inf_comm _ _
        rw [hcomm]
        let eT : Arrow.mk (terminal.from (F.value (vertexLabel φ s))) ≅
            Arrow.mk (MarkedSSet.isTerminalSharpPoint.from (F.value (vertexLabel φ s))) :=
          Arrow.isoMk (Iso.refl _) (terminalIsTerminal.uniqueUpToIso MarkedSSet.isTerminalSharpPoint)
            (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
        exact ((MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp.arrow_mk_iso_iff
          eT).2 (hF (vertexLabel φ s))
      have hmateW : WeakEquivalence
          ((markedVertexFiber s).map j ≫ (coherentMarkedUnstraighteningFiberIso φ s).hom.app F) := by
        have hiff := hCrit ((markedVertexFiber s).obj (markedCartesianMappingSimplexOver D))
          (F.value (vertexLabel φ s))
          ((markedVertexFiber s).map j ≫ (coherentMarkedUnstraighteningFiberIso φ s).hom.app F)
        exact hiff.2 (by rw [weakEquivalence_iff, hMW]; exact hcomp)
      rw [weakEquivalence_iff, hMW] at hmateW
      have hIsoW : MarkedSSet.absoluteCartesianEquivalences
          ((coherentMarkedUnstraighteningFiberIso φ s).hom.app F) :=
        MarkedSSet.isCartesianEquivalence_of_isIso
          (MarkedSSet.overPointFunctor.map ((coherentMarkedUnstraighteningFiberIso φ s).hom.app F))
      exact MarkedSSet.absoluteCartesianEquivalences.of_postcomp _ _ hIsoW hmateW
  -- Transport `isCartesianEquivalence_markedCartesianMappingSimplexComparison hq` along `hm`
  have hcomp_cart : MarkedSSet.IsCartesianEquivalence (markedCartesianMappingSimplexComparison hq) :=
    isCartesianEquivalence_markedCartesianMappingSimplexComparison hq
  let eU : (coherentMarkedUnstraighteningFunctor φ).obj F ≅
      MarkedSSetOver.mk (MarkedSSet.natural r hr) r :=
    Over.isoMk (eqToIso hm) (MarkedSSet.hom_ext (by
      have heqHom : (eqToIso hm).hom.hom = 𝟙 _ := eqToHom_marked_hom hm rfl
      change (eqToIso hm).hom.hom ≫ r = r
      rw [heqHom, Category.id_comp]))
  have hj_eq : j = markedCartesianMappingSimplexComparison hq ≫ eU.inv := by
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    have heqInv : (eqToIso hm).inv.hom = 𝟙 _ := eqToHom_marked_hom hm.symm rfl
    change j.left.hom = j.left.hom ≫ (eqToIso hm).inv.hom
    rw [heqInv]
    exact (Category.comp_id _).symm
  change MarkedSSet.IsCartesianEquivalence j
  rw [hj_eq]
  exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _ hcomp_cart
    (MarkedSSet.isCartesianEquivalence_of_isIso eU.inv)

/-- Direction `(⇐)` for an arbitrary `X : MarkedSSetOver Δ[n]`: if `a : St⁺(X) ⟶ F` is an
objectwise Cartesian equivalence into a projectively fibrant diagram `F`, then its transpose
`j : X ⟶ Un⁺(F)` is a Cartesian equivalence over `Δ[n]`. -/
private theorem isCartesianEquivalence_mate_of_objectwiseCartesianEquivalence {n : ℕ}
    (X : MarkedSSetOver (Δ[n] : SSet.{u}))
    {F : MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))}
    (hF : F.IsProjectivelyFibrant)
    (a : (coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))).obj X ⟶ F)
    (ha : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences _ a) :
    MarkedSSet.IsCartesianEquivalence
      ((coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))).homEquiv X F a) := by
  let φ := 𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))
  let adj := coherentMarkedStraighteningAdjunction φ
  let j := adj.homEquiv X F a
  -- Step 1: Marked-anodyne replacement `iX : X ⟶ Y` with `Y` naturally marked Cartesian fibration
  let Y := (MarkedSSet.markedAnodyneReplacement (Δ[n] : SSet.{u})).obj X
  let iX : X ⟶ Y := (MarkedSSet.markedAnodyneReplacementUnit (Δ[n] : SSet.{u})).app X
  have hiX_anodyne : MarkedSSet.markedAnodyne iX.left :=
    MarkedSSet.markedAnodyneReplacementUnit_markedAnodyne X
  have hiX_cart : MarkedSSet.IsCartesianEquivalence iX :=
    MarkedSSet.isCartesianEquivalence_of_markedAnodyne iX hiX_anodyne
  obtain ⟨hp, hmY⟩ := MarkedSSet.markedAnodyneReplacement_exists_eq_natural X
  -- Step 2: Approximate `Y` by a Cartesian mapping simplex `q : M^♮(D) ⟶ Y` (HTT Prop 3.2.2.7 / 3.2.2.14)
  obtain ⟨D, qHom, hq⟩ := exists_cartesianMappingSimplexQuasiEquivalence hp
  let eY : MarkedSSetOver.mk (MarkedSSet.natural Y.hom.hom hp) Y.hom.hom ≅ Y :=
    Over.isoMk (eqToIso hmY.symm) (MarkedSSet.hom_ext (by
      have heqHom : (eqToIso hmY.symm).hom.hom = 𝟙 _ := eqToHom_marked_hom hmY.symm rfl
      change (eqToIso hmY.symm).hom.hom ≫ Y.hom.hom = Y.hom.hom
      rw [heqHom, Category.id_comp]))
  let q : markedCartesianMappingSimplexOver D ⟶ Y :=
    markedCartesianMappingSimplexComparison hq ≫ eY.hom
  have hq_cart : MarkedSSet.IsCartesianEquivalence q :=
    (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (isCartesianEquivalence_markedCartesianMappingSimplexComparison hq)
      (MarkedSSet.isCartesianEquivalence_of_isIso eY.hom)
  -- Step 3: Extend `j : X ⟶ Un⁺ F` along the marked anodyne map `iX : X ⟶ Y`
  have hU_rlp : MarkedSSet.markedAnodyne.rlp
      ((coherentMarkedUnstraighteningFunctor φ).obj F).hom :=
    rlp_markedAnodyne_coherentMarkedUnstraightening φ hF
  have hsq : CommSq j.left iX.left ((coherentMarkedUnstraighteningFunctor φ).obj F).hom Y.hom :=
    ⟨by rw [Over.w j, Over.w iX]⟩
  obtain ⟨l⟩ := ((hU_rlp iX.left hiX_anodyne).sq_hasLift hsq).exists_lift
  let j' : Y ⟶ (coherentMarkedUnstraighteningFunctor φ).obj F := Over.homMk l.l l.fac_right
  have hij' : iX ≫ j' = j := Over.OverMorphism.ext l.fac_left
  let j'' : markedCartesianMappingSimplexOver D ⟶ (coherentMarkedUnstraighteningFunctor φ).obj F :=
    q ≫ j'
  -- Step 4: Show the transpose `a'' : St⁺(M^♮(D)) ⟶ F` of `j''` is an objectwise Cartesian equivalence
  let a' := (adj.homEquiv Y F).symm j'
  let a'' := (adj.homEquiv (markedCartesianMappingSimplexOver D) F).symm j''
  have ha_fac : (coherentMarkedStraighteningFunctor φ).map iX ≫ a' = a := by
    have h1 := adj.homEquiv_naturality_left_symm iX j'
    rw [hij'] at h1
    exact h1.symm.trans ((adj.homEquiv X F).symm_apply_apply a)
  have ha''_fac : (coherentMarkedStraighteningFunctor φ).map q ≫ a' = a'' :=
    (adj.homEquiv_naturality_left_symm q j').symm
  have hStiX : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences _
      ((coherentMarkedStraighteningFunctor φ).map iX) :=
    coherentMarkedStraightening_map_objectwiseCartesianEquivalence φ iX hiX_cart
  have hStq : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences _
      ((coherentMarkedStraighteningFunctor φ).map q) :=
    coherentMarkedStraightening_map_objectwiseCartesianEquivalence φ q hq_cart
  have ha'_eq : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences _ a' := by
    intro b
    have hcomp := congrArg (MarkedSimplicialPresheafDiagram.evaluateAt b).map ha_fac
    rw [(MarkedSimplicialPresheafDiagram.evaluateAt b).map_comp] at hcomp
    exact MarkedSSet.absoluteCartesianEquivalences.of_precomp _ _ (hStiX b) (hcomp.symm ▸ ha b)
  have ha''_eq : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences _ a'' := by
    intro b
    have hcomp := congrArg (MarkedSimplicialPresheafDiagram.evaluateAt b).map ha''_fac
    rw [(MarkedSimplicialPresheafDiagram.evaluateAt b).map_comp] at hcomp
    change MarkedSSet.absoluteCartesianEquivalences ((MarkedSimplicialPresheafDiagram.evaluateAt b).map a'')
    rw [← hcomp]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (hStq b) (ha'_eq b)
  -- Step 5: Apply the mapping-simplex case to `a''`, then conclude for `j'` and `j` by 2-out-of-3
  have hj''_cart : MarkedSSet.IsCartesianEquivalence j'' := by
    have h1 := isCartesianEquivalence_mate_mappingSimplex D hF a'' ha''_eq
    rwa [(adj.homEquiv (markedCartesianMappingSimplexOver D) F).apply_symm_apply] at h1
  have hj'_cart : MarkedSSet.IsCartesianEquivalence j' :=
    (MarkedSSet.cartesianEquivalences _).of_precomp q j' hq_cart hj''_cart
  change MarkedSSet.IsCartesianEquivalence j
  rw [← hij']
  exact (MarkedSSet.cartesianEquivalences _).comp_mem iX j' hiX_cart hj'_cart

end MateEquivalence

/-! ## Section 3: HTT Proposition 3.2.3.4 (Quillen equivalence over `Δ[n]`) -/

section Proposition3234

/-- HTT Proposition 3.2.3.4 (model-class form). For every `n : ℕ`, with respect to the
Cartesian model structure on `MarkedSSetOver Δ[n]` and the projective model structure on
`MarkedSimplicialPresheafDiagram (ℭ[Δ[n]])`, the marked straightening-unstraightening
adjunction `(St⁺_{Δ[n]}, Un⁺_{Δ[n]})` is a Quillen equivalence. -/
theorem isQuillenEquivalence_markedSimplexStraightening (n : ℕ)
    [ModelCategory (MarkedSSetOver (Δ[n] : SSet.{u}))]
    (hSC : HomotopicalAlgebra.cofibrations (MarkedSSetOver (Δ[n] : SSet.{u})) =
      MarkedSSet.cofibrationsOver (Δ[n] : SSet.{u}))
    (hSW : weakEquivalences (MarkedSSetOver (Δ[n] : SSet.{u})) =
      MarkedSSet.cartesianEquivalences (Δ[n] : SSet.{u}))
    [ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u})))]
    (hBC : HomotopicalAlgebra.cofibrations
      (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
      MarkedSimplicialPresheafDiagram.projectiveCofibrations
        (coherentRealization.obj (Δ[n] : SSet.{u})))
    (hBW : weakEquivalences
      (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
      MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences
        (coherentRealization.obj (Δ[n] : SSet.{u})))
    (hBF : fibrations
      (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
      MarkedSimplicialPresheafDiagram.projectiveFibrations
        (coherentRealization.obj (Δ[n] : SSet.{u}))) :
    (isQuillenAdjunction_coherentMarkedStraightening
      (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))) hSC hSW hBC hBW).leftDerived.IsEquivalence := by
  let B := coherentRealization.obj (Δ[n] : SSet.{u})
  let φ : B ⟶ B := 𝟙 B
  let adj := coherentMarkedStraighteningAdjunction φ
  let hQ := isQuillenAdjunction_coherentMarkedStraightening φ hSC hSW hBC hBW
  have hFib : ∀ G : MarkedSimplicialPresheafDiagram B, IsFibrant G → G.IsProjectivelyFibrant := by
    intro G hG
    rw [MarkedSimplicialPresheafDiagram.isProjectivelyFibrant_iff_projectiveFibration]
    have ht : fibrations (MarkedSimplicialPresheafDiagram B) (terminal.from G) :=
      (fibration_iff _).1 hG
    rw [hBF] at ht
    let eT : Arrow.mk (terminal.from G) ≅
        Arrow.mk (MarkedSimplicialPresheafDiagram.toTerminalDiagram G) :=
      Arrow.isoMk (Iso.refl G)
        (terminalIsTerminal.uniqueUpToIso (MarkedSimplicialPresheafDiagram.isTerminalDiagram B))
        ((MarkedSimplicialPresheafDiagram.isTerminalDiagram B).hom_ext _ _)
    intro b
    have hb := ht b
    let eTb : Arrow.mk (MarkedSimplicialPresheafDiagram.component (terminal.from G) b) ≅
        Arrow.mk (MarkedSimplicialPresheafDiagram.component
          (MarkedSimplicialPresheafDiagram.toTerminalDiagram G) b) :=
      (MarkedSimplicialPresheafDiagram.evaluateAt b).mapArrow.mapIso eT
    exact ((MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp.arrow_mk_iso_iff
      eTb).1 hb
  apply hQ.left_isEquivalence_iff_criterion.2
  intro X F _ hF_fib j
  have hF : F.IsProjectivelyFibrant := hFib F hF_fib
  let a := (adj.homEquiv X F).symm j
  constructor
  · -- `(⇒)`: `j : X ⟶ Un⁺(F)` is Cartesian ⇒ `a = (adj.homEquiv X F).symm j : St⁺(X) ⟶ F` is objectwise Cartesian
    intro hj
    rw [weakEquivalence_iff, hSW] at hj
    let d := MorphismProperty.factorizationData
      (trivialCofibrations (MarkedSimplicialPresheafDiagram B))
      (fibrations (MarkedSimplicialPresheafDiagram B)) a
    have hu_w : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B d.i := by
      rw [← hBW]
      exact d.hi.2
    have hF'_fib : IsFibrant d.Z := by
      rw [isFibrant_iff, fibration_iff]
      have hterm : d.p ≫ terminal.from F = terminal.from d.Z := terminal.hom_ext _ _
      rw [← hterm]
      exact (fibrations _).comp_mem d.p (terminal.from F) d.hp ((fibration_iff _).1 hF_fib)
    have hF' : d.Z.IsProjectivelyFibrant := hFib d.Z hF'_fib
    have hji_cart : MarkedSSet.IsCartesianEquivalence (adj.homEquiv X d.Z d.i) :=
      isCartesianEquivalence_mate_of_objectwiseCartesianEquivalence X hF' d.i hu_w
    have hfac : adj.homEquiv X d.Z d.i ≫ (coherentMarkedUnstraighteningFunctor φ).map d.p = j := by
      rw [← adj.homEquiv_naturality_right, d.fac]
      exact (adj.homEquiv X F).apply_symm_apply j
    have hUb_cart : MarkedSSet.IsCartesianEquivalence
        ((coherentMarkedUnstraighteningFunctor φ).map d.p) :=
      (MarkedSSet.cartesianEquivalences _).of_precomp _ _ hji_cart (hfac.symm ▸ hj)
    have hb_w : MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B d.p :=
      isObjectwiseCartesianEquivalence_of_unstraightening φ (isEssentiallySurjective_id B)
        hF' hF d.p hUb_cart
    change WeakEquivalence a
    rw [weakEquivalence_iff, hBW, ← d.fac]
    intro b
    change MarkedSSet.absoluteCartesianEquivalences
      ((MarkedSimplicialPresheafDiagram.evaluateAt b).map (d.i ≫ d.p))
    rw [(MarkedSimplicialPresheafDiagram.evaluateAt b).map_comp]
    exact MarkedSSet.absoluteCartesianEquivalences.comp_mem _ _ (hu_w b) (hb_w b)
  · -- `(⇐)`: `a = (adj.homEquiv X F).symm j` is objectwise Cartesian ⇒ `j` is Cartesian
    intro ha
    change WeakEquivalence a at ha
    rw [weakEquivalence_iff, hBW] at ha
    rw [weakEquivalence_iff, hSW]
    have h1 := isCartesianEquivalence_mate_of_objectwiseCartesianEquivalence X hF a ha
    rwa [(adj.homEquiv X F).apply_symm_apply] at h1

/-- HTT Proposition 3.2.3.4 (existence form). On the Cartesian model category on
`MarkedSSetOver Δ[n]` and the projective model category on
`MarkedSimplicialPresheafDiagram (ℭ[Δ[n]])`, marked coherent straightening and
unstraightening form a Quillen equivalence. -/
theorem exists_quillenEquivalence_markedSimplexStraightening (n : ℕ) :
    ∃ (M : ModelCategory (MarkedSSetOver (Δ[n] : SSet.{u})))
      (N : ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u})))),
      letI := M
      letI := N
      HomotopicalAlgebra.cofibrations (MarkedSSetOver (Δ[n] : SSet.{u})) =
        MarkedSSet.cofibrationsOver (Δ[n] : SSet.{u}) ∧
      weakEquivalences (MarkedSSetOver (Δ[n] : SSet.{u})) =
        MarkedSSet.cartesianEquivalences (Δ[n] : SSet.{u}) ∧
      fibrations (MarkedSSetOver (Δ[n] : SSet.{u})) =
        (MarkedSSet.cofibrationsOver (Δ[n] : SSet.{u}) ⊓
          MarkedSSet.cartesianEquivalences (Δ[n] : SSet.{u})).rlp ∧
      HomotopicalAlgebra.cofibrations
        (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
        MarkedSimplicialPresheafDiagram.projectiveCofibrations
          (coherentRealization.obj (Δ[n] : SSet.{u})) ∧
      weakEquivalences
        (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
        MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences
          (coherentRealization.obj (Δ[n] : SSet.{u})) ∧
      fibrations
        (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[n] : SSet.{u}))) =
        MarkedSimplicialPresheafDiagram.projectiveFibrations
          (coherentRealization.obj (Δ[n] : SSet.{u})) ∧
      ∃ h : IsQuillenAdjunction
          (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u})))),
        h.leftDerived.IsEquivalence := by
  obtain ⟨M, _, hSC, hSW, hSF, _⟩ := MarkedSSet.exists_cartesianModelCategory (Δ[n] : SSet.{u})
  obtain ⟨N, hBC, hBW, hBF, _⟩ :=
    MarkedSimplicialPresheafDiagram.exists_projectiveModelCategory
      (coherentRealization.obj (Δ[n] : SSet.{u}))
  let := M
  let := N
  exact ⟨M, N, hSC, hSW, hSF, hBC, hBW, hBF,
    isQuillenAdjunction_coherentMarkedStraightening
      (𝟙 (coherentRealization.obj (Δ[n] : SSet.{u}))) hSC hSW hBC hBW,
    isQuillenEquivalence_markedSimplexStraightening n hSC hSW hBC hBW hBF⟩

end Proposition3234

end

end HigherToposTheory
