module

public import HigherToposTheory.Chapter5.FilteredCofinalPoset.StagePointComma
public import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Cofinal filtered posets

The compatible simplices form a subcomplex of the product of the nerve of
the indexing poset and the target. Its projection to the nerve lifts
boundaries by filling in the last stage at its chosen strongly final
vertex. A section then gives the map used in HTT Proposition 5.3.1.18.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (IsFinal SmallFinalSubcomplex boundaryLastVertex)

universe u

namespace HigherToposTheory

noncomputable section

variable {A : Type u} [PartialOrder A] {K : SSet.{u}}

private theorem nerve_map_obj {d e : SimplexCategory} (f : e ⟶ d)
    (t : (nerve A).obj (op d)) (i : Fin (e.len + 1)) :
    ((nerve A).map f.op t).obj i = t.obj (f.toOrderHom i) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private def compatibleSimplices (B : A →o K.Subcomplex) (v : ∀ a, (B a : SSet.{u}) _⦋0⦌) :
    (nerve A ⊗ K).Subcomplex where
  obj d := {p | (∀ (e : SimplexCategory) (f : e ⟶ d.unop),
    K.map f.op p.2 ∈ (B (p.1.obj (f.toOrderHom (Fin.last e.len)))).obj (op e)) ∧
    ∀ i : Fin (d.unop.len + 1),
      K.map (SimplexCategory.const ⦋0⦌ d.unop i).op p.2 = (v (p.1.obj i)).val}
  map := by
    intro d d' g p hp
    refine ⟨?_, ?_⟩
    · intro e f
      change K.map f.op (K.map g p.2) ∈
        (B (((nerve A).map g p.1).obj (f.toOrderHom (Fin.last e.len)))).obj (op e)
      rw [← Functor.map_comp_apply]
      exact hp.1 e (f ≫ g.unop)
    · intro i
      change K.map (SimplexCategory.const ⦋0⦌ d'.unop i).op (K.map g p.2) =
        (v (((nerve A).map g p.1).obj i)).val
      rw [← Functor.map_comp_apply, ← op_comp_unop, Quiver.Hom.unop_op, SimplexCategory.const_comp]
      exact hp.2 (g.unop.toOrderHom i)

private theorem compatibleSimplices_mem_last (B : A →o K.Subcomplex)
    (v : ∀ a, (B a : SSet.{u}) _⦋0⦌) {d : SimplexCategory}
    (p : (compatibleSimplices B v : SSet.{u}).obj (op d)) :
    p.val.2 ∈ (B (p.val.1.obj (Fin.last d.len))).obj (op d) := by
  have hp := p.property.1 d (𝟙 d)
  change K.map (𝟙 (op d)) p.val.2 ∈ (B (p.val.1.obj (Fin.last d.len))).obj (op d) at hp
  simpa only [Functor.map_id_apply] using hp

private theorem compatibleSimplices_vertex (B : A →o K.Subcomplex)
    (v : ∀ a, (B a : SSet.{u}) _⦋0⦌)
    (p : (compatibleSimplices B v : SSet.{u}) _⦋0⦌) :
    p.val.2 = (v (p.val.1.obj 0)).val := by
  have h := p.property.2 (0 : Fin 1)
  change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op p.val.2 = _ at h
  simpa only [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply] using h

private theorem simplexMap_app {X : SSet.{u}} {n : ℕ} (b : Δ[n] ⟶ X)
    {d : SimplexCategory} (f : d ⟶ ⦋n⦌) :
    b.app (op d) (stdSimplex.objEquiv.symm f) = X.map f.op (yonedaEquiv b) := by
  rw [← yonedaEquiv_symm_app_objEquiv_symm, Equiv.symm_apply_apply]

private theorem ordinal_last_of_surjective {d e : SimplexCategory} (f : d ⟶ e)
    (hf : Function.Surjective f.toOrderHom) :
    f.toOrderHom (Fin.last d.len) = Fin.last e.len := by
  obtain ⟨i, hi⟩ := hf (Fin.last e.len)
  exact le_antisymm (Fin.le_last _) (hi ▸ f.toOrderHom.monotone (Fin.le_last i))

set_option backward.isDefEq.respectTransparency false in
private theorem compatibleSimplices_lift_boundary (B : A →o K.Subcomplex)
    (v : ∀ a, (B a : SSet.{u}) _⦋0⦌) (hv : ∀ a, IsFinal (B a) (v a))
    (n : ℕ) {a : (∂Δ[n] : SSet.{u}) ⟶ compatibleSimplices B v} {b : Δ[n] ⟶ nerve A}
    (sq : CommSq a (∂Δ[n]).ι ((compatibleSimplices B v).ι ≫ fst _ _) b) :
    sq.HasLift := by
  let Z := compatibleSimplices B v
  let t := yonedaEquiv b
  let k := a ≫ Z.ι ≫ snd _ _
  let L := B (t.obj (Fin.last n))
  have ha₁ {d : SimplexCategory} (p : (∂Δ[n] : SSet.{u}).obj (op d)) :
      (a.app (op d) p).val.1 = b.app (op d) p.val := by
    have h := ConcreteCategory.congr_hom (congr_app sq.w (op d)) p
    exact h
  have ha₂ {d : SimplexCategory} (p : (∂Δ[n] : SSet.{u}).obj (op d)) :
      k.app (op d) p = (a.app (op d) p).val.2 := rfl
  have hb {d : SimplexCategory} (f : d ⟶ ⦋n⦌) (i : Fin (d.len + 1)) :
      (b.app (op d) (stdSimplex.objEquiv.symm f)).obj i = t.obj (f.toOrderHom i) :=
    (congrArg (·.obj i) (simplexMap_app b f)).trans (nerve_map_obj f t i)
  -- Each boundary simplex already lies in its own last stage.
  have hk : Subcomplex.range k ≤ L := by
    intro d y hy
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨f, hf⟩ := stdSimplex.objEquiv.symm.surjective p.val
    have hp := compatibleSimplices_mem_last B v (a.app d p)
    have hindex :
        (a.app d p).val.1.obj (Fin.last d.unop.len) = t.obj (f.toOrderHom (Fin.last d.unop.len)) :=
      calc
        _ = (b.app d p.val).obj (Fin.last d.unop.len) :=
          congrArg (fun z : (nerve A).obj d ↦ z.obj (Fin.last d.unop.len)) (ha₁ p)
        _ = _ := (congrArg (fun q ↦ (b.app d q).obj (Fin.last d.unop.len)) hf.symm).trans
          (hb f (Fin.last d.unop.len))
    rw [ha₂]
    apply B.monotone _ d hp
    rw [hindex]
    exact leOfHom (t.map (homOfLE (Fin.le_last _)))
  let kL := Subcomplex.lift k hk
  have hkLift : kL ≫ L.ι = k := Subcomplex.lift_ι k hk
  obtain ⟨g, hg, hgVertex⟩ : ∃ g : Δ[n] ⟶ L, (∂Δ[n]).ι ≫ g = kL ∧
      ∀ i : Fin (n + 1), (g ≫ L.ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        (v (t.obj i)).val := by
    cases n with
    | zero =>
      let g : Δ[0] ⟶ L := yonedaEquiv.symm (v (t.obj (Fin.last 0)))
      have hinit : IsInitial (∂Δ[0] : SSet.{u}) := by
        rw [boundary_zero]
        exact Subcomplex.isInitialBot
      refine ⟨g, hinit.hom_ext _ _, ?_⟩
      intro i
      have hi : i = Fin.last 0 := Fin.ext (by omega)
      subst i
      change (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last 0))).val = _
      have he : stdSimplex.obj₀Equiv.symm (Fin.last 0) = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.obj₀Equiv.injective
        rfl
      rw [he, show g = yonedaEquiv.symm (v (t.obj (Fin.last 0))) from rfl,
        yonedaEquiv_symm_app_objEquiv_symm, op_id, Functor.map_id_apply]
    | succ n =>
      let vertex (i : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm i, by
          rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
          trivial⟩
      have hvertex (i : Fin (n + 2)) :
          k.app (op ⦋0⦌) (vertex i) = (v (t.obj i)).val := by
        have hp := compatibleSimplices_vertex B v (a.app (op ⦋0⦌) (vertex i))
        rw [ha₁ (vertex i)] at hp
        have hindex : (b.app (op ⦋0⦌) (vertex i).val).obj 0 = t.obj i :=
          hb (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i) 0
        rw [hindex] at hp
        exact (ha₂ (vertex i)).trans hp
      have hlast : kL.app (op ⦋0⦌) (boundaryLastVertex n) =
          v (t.obj (Fin.last (n + 1))) := by
        apply Subtype.ext
        exact (ConcreteCategory.congr_hom (congr_app hkLift (op ⦋0⦌))
          (boundaryLastVertex n)).trans (hvertex (Fin.last (n + 1)))
      obtain ⟨g, hg⟩ := hv (t.obj (Fin.last (n + 1))) n kL hlast
      refine ⟨g, hg, fun i ↦ ?_⟩
      have hcomp : (∂Δ[n + 1]).ι ≫ g ≫ L.ι = k := by rw [← Category.assoc, hg, hkLift]
      exact (ConcreteCategory.congr_hom (congr_app hcomp (op ⦋0⦌)) (vertex i)).trans (hvertex i)
  have hgBoundary : (∂Δ[n]).ι ≫ g ≫ L.ι = k := by
    rw [← Category.assoc, hg, hkLift]
  let m := CartesianMonoidalCategory.lift b (g ≫ L.ι)
  have hm : Subcomplex.range m ≤ Z := by
    intro d y hy
    obtain ⟨p, rfl⟩ := hy
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective p
    refine ⟨?_, ?_⟩
    · intro e r
      let s : e ⟶ ⦋n⦌ := r ≫ f
      have hx : K.map r.op ((g ≫ L.ι).app d (stdSimplex.objEquiv.symm f)) =
          (g ≫ L.ι).app (op e) (stdSimplex.objEquiv.symm s) := by
        rw [simplexMap_app, ← Functor.map_comp_apply, ← op_comp, ← simplexMap_app]
      have hi : (b.app d (stdSimplex.objEquiv.symm f)).obj (r.toOrderHom (Fin.last e.len)) =
          t.obj (s.toOrderHom (Fin.last e.len)) := hb f _
      change K.map r.op ((g ≫ L.ι).app d (stdSimplex.objEquiv.symm f)) ∈
        (B ((b.app d (stdSimplex.objEquiv.symm f)).obj _)).obj _
      rw [hx, hi]
      -- A surjective operator has the same last stage. All other
      -- restrictions are fixed by the boundary lift.
      by_cases hs : Function.Surjective s.toOrderHom
      · rw [ordinal_last_of_surjective s hs]
        exact (g.app (op e) (stdSimplex.objEquiv.symm s)).property
      · let q : (∂Δ[n] : SSet.{u}).obj (op e) := ⟨stdSimplex.objEquiv.symm s, hs⟩
        have hq := ConcreteCategory.congr_hom (congr_app hgBoundary (op e)) q
        change (g ≫ L.ι).app (op e) (stdSimplex.objEquiv.symm s) = k.app (op e) q at hq
        rw [hq, ha₂]
        have hmem := compatibleSimplices_mem_last B v (a.app (op e) q)
        rw [ha₁, show q.val = stdSimplex.objEquiv.symm s from rfl, hb] at hmem
        exact hmem
    · intro i
      let r := SimplexCategory.const ⦋0⦌ d.unop i
      change K.map r.op ((g ≫ L.ι).app d (stdSimplex.objEquiv.symm f)) =
        (v ((b.app d (stdSimplex.objEquiv.symm f)).obj i)).val
      rw [hb, simplexMap_app, ← Functor.map_comp_apply, ← op_comp, ← simplexMap_app]
      exact hgVertex (f.toOrderHom i)
  let l := Subcomplex.lift m hm
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply (cancel_mono Z.ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact sq.w.symm
    · rw [Category.assoc, lift_snd]
      exact hgBoundary
  · rw [← Category.assoc, Subcomplex.lift_ι, lift_fst]

set_option backward.isDefEq.respectTransparency false in
/-- For a monotone family of stages with chosen strongly final vertices, there is
a simplicial map from the nerve of the indexing poset that sends every simplex
into the stage of its last vertex and preserves all the chosen vertices. -/
theorem exists_stageCompatible_nerveMap (B : A →o K.Subcomplex)
    (v : ∀ a, (B a : SSet.{u}) _⦋0⦌) (hv : ∀ a, IsFinal (B a) (v a)) :
    ∃ j : nerve A ⟶ K,
      (∀ a, j.app (op ⦋0⦌) (ComposableArrows.mk₀ a) = (v a).val) ∧
      ∀ (n : ℕ) (t : (nerve A) _⦋n⦌),
        j.app (op ⦋n⦌) t ∈ (B (t.obj (Fin.last n))).obj (op ⦋n⦌) := by
  let Z := compatibleSimplices B v
  let p : (Z : SSet.{u}) ⟶ nerve A := Z.ι ≫ fst _ _
  have hp : (monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    exact (trivialKanFibrations_iff p).2 (fun n ↦ ⟨fun sq ↦
      compatibleSimplices_lift_boundary B v hv n sq⟩)
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hp
  have hfst {d : SimplexCategory} (t : (nerve A).obj (op d)) :
      (s.app (op d) t).val.1 = t := by
    have h := ConcreteCategory.congr_hom (congr_app hs (op d)) t
    exact h
  refine ⟨s ≫ Z.ι ≫ snd _ _, ?_, fun n t ↦ ?_⟩
  · intro a
    let t := ComposableArrows.mk₀ a
    have h := compatibleSimplices_vertex B v (s.app (op ⦋0⦌) t)
    rw [hfst] at h
    exact h
  · have h := compatibleSimplices_mem_last B v (s.app (op ⦋n⦌) t)
    rw [hfst] at h
    exact h

/-- The small-final stage construction gives a cofinal map into the actual
codiscrete product. Its domain is the nerve of the inclusion poset. -/
theorem exists_cofinal_smallFinalSubcomplexMap
    {C : SSet.{u}} {D : Type u} {κ : Cardinal.{u}} (hC : IsKappaFiltered C κ)
    (hD : κ ≤ Cardinal.mk D) :
    ∃ j : nerve (SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ) ⟶ C ⊗ nerve (Codiscrete D),
      IsCofinal j := by
  let K := C ⊗ nerve (Codiscrete D)
  let A := SmallFinalSubcomplex K κ
  let B : A →o K.Subcomplex := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let v (a : A) : (B a : SSet.{u}) _⦋0⦌ := Classical.choose a.property.2
  have hv (a : A) : IsFinal (B a) (v a) := Classical.choose_spec a.property.2
  obtain ⟨j, hjVertex, hjStage⟩ := exists_stageCompatible_nerveMap B v hv
  let : C.Quasicategory := hC.1
  let : K.Quasicategory := SSet.quasicategory_of_innerFibration (snd C (nerve (Codiscrete D)))
  refine ⟨j, (isCofinal_iff_isWeaklyContractible_pullback j).2 (fun x ↦ ?_)⟩
  exact (isKappaFiltered_stagePointComma hC hD v hv hjVertex hjStage (SSet.const x)).isWeaklyContractible

/-- The bounded construction uses a label type of cardinality at least `κ`
in the same universe as the target. The map is the composite with the actual
projection of the codiscrete product. -/
theorem exists_cofinal_filteredPoset_of_cardinal_le
    {C : SSet.{u}} {D : Type u} {κ : Cardinal.{u}} (hC : IsKappaFiltered C κ)
    (hD : κ ≤ Cardinal.mk D) :
    ∃ (A : Type u) (_ : PartialOrder A) (j : nerve A ⟶ C),
      IsKappaFiltered (nerve A) κ ∧ IsCofinal j := by
  have hDpos : 0 < Cardinal.mk D :=
    Cardinal.aleph0_pos.trans_le (hC.2.1.aleph0_le.trans hD)
  let : Nonempty D := Cardinal.mk_ne_zero_iff.1 (ne_of_gt hDpos)
  obtain ⟨j, hj⟩ := exists_cofinal_smallFinalSubcomplexMap hC hD
  let A := SmallFinalSubcomplex (C ⊗ nerve (Codiscrete D)) κ
  have hA : IsKappaFiltered (nerve A) κ :=
    (isKappaFiltered_iff_shared (nerve A) κ).2
      (((isKappaFiltered_iff_shared C κ).1 hC).nerve_smallFinalSubcomplex hD)
  exact ⟨A, inferInstance, j ≫ fst _ _, hA,
    hj.comp (isCofinal_of_trivialKanFibrations (SSet.trivialKanFibration_fst_nerveCodiscrete C D))⟩

/-- HTT Proposition 5.3.1.18 in the same universe. Every `κ`-filtered
quasicategory admits a cofinal map from the nerve of a `κ`-filtered poset
when the regular cardinal and the simplices are in a common universe. -/
theorem exists_cofinal_filteredPoset {C : SSet.{u}} {κ : Cardinal.{u}}
    (hC : IsKappaFiltered C κ) :
    ∃ (A : Type u) (_ : PartialOrder A) (j : nerve A ⟶ C),
      (∀ S : Set A, HasCardinalLT S κ → ∃ b : A, ∀ a ∈ S, a ≤ b) ∧ IsCofinal j := by
  obtain ⟨A, inst, j, hA, hj⟩ :=
    exists_cofinal_filteredPoset_of_cardinal_le (D := κ.out) hC (Cardinal.mk_out κ).ge
  exact ⟨A, inst, j, (isKappaFiltered_nerve_iff hC.2.1).1 hA, hj⟩

end

end HigherToposTheory
