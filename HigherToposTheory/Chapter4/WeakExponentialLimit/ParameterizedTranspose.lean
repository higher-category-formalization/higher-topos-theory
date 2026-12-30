module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ParameterizedUnitDiagonals
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.MateTriangles
import HigherToposTheory.Chapter1.FunctorSimplicialSets
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Transposition on cylinder mapping spaces

Uncurry the diagonal identity to compare families of triangles. In particular,
we can use the very same map to the cylinder mapping space for both composites,
not just maps whose values agree on components.
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.IntervalCorrespondence
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C U V : SSet.{u}}

local notation "I" => Δ[1]

/-- A triangle of families of arrows, with all three faces prescribed. -/
def ComposesOver (f g k : V ⊗ I ⟶ C) : Prop :=
  ∃ s : V ⊗ Δ[2] ⟶ C, V ◁ stdSimplex.δ 2 ≫ s = f ∧
    V ◁ stdSimplex.δ 0 ≫ s = g ∧ V ◁ stdSimplex.δ 1 ≫ s = k

theorem ComposesOver.whisker {f g k : V ⊗ I ⟶ C} (t : ComposesOver f g k)
    (u : U ⟶ V) (r : C ⟶ C) :
    ComposesOver ((u ▷ I) ≫ f ≫ r) ((u ▷ I) ≫ g ≫ r) ((u ▷ I) ≫ k ≫ r) := by
  obtain ⟨s, rfl, rfl, rfl⟩ := t
  refine ⟨(u ▷ Δ[2]) ≫ s ≫ r, ?_, ?_, ?_⟩ <;>
    rw [← Category.assoc, whisker_exchange, Category.assoc, Category.assoc]

private theorem comp_iff [C.Quasicategory] {a b c : ((ihom V).obj C) _⦋0⦌}
    (f : Edge a b) (g : Edge b c) (k : Edge a c) {F G K : V ⊗ I ⟶ C}
    (hf : curry F = SSet.yonedaEquiv.symm f.edge)
    (hg : curry G = SSet.yonedaEquiv.symm g.edge)
    (hk : curry K = SSet.yonedaEquiv.symm k.edge) :
    ComposesOver F G K ↔ homMk f ≫ homMk g = homMk k := by
  let M := (ihom V).obj C
  let : M.Quasicategory := functorSimplicialSet_quasicategory V C
  have face (i : Fin 3) (s : V ⊗ Δ[2] ⟶ C) (H : V ⊗ I ⟶ C) (e : M _⦋1⦌)
      (he : curry H = SSet.yonedaEquiv.symm e) :
      V ◁ stdSimplex.δ i ≫ s = H ↔ M.δ i (SSet.yonedaEquiv (curry s)) = e := by
    rw [← (SSet.yonedaEquiv.symm.injective.eq_iff),
      ← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← curry_natural_left, ← he]
    exact ⟨congrArg curry, fun h ↦ curry_injective h⟩
  constructor
  · rintro ⟨s, h₂, h₀, h₁⟩
    exact homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv (curry s))
      ((face 2 s F _ hf).1 h₂) ((face 0 s G _ hg).1 h₀) ((face 1 s K _ hk).1 h₁))
  · intro h
    obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    let s := uncurry (SSet.yonedaEquiv.symm t.simplex)
    refine ⟨s, (face 2 s F _ hf).2 ?_, (face 0 s G _ hg).2 ?_, (face 1 s K _ hk).2 ?_⟩ <;>
      rw [show curry s = _ from curry_uncurry _, Equiv.apply_symm_apply]
    · exact t.d₂
    · exact t.d₀
    · exact t.d₁

-- Parameter first, as in `cylinderFamilyPrism`.
local notation "prism(" p ")" => Iso.hom (β_ _ I) ≫ Subtype.val (cylinderMappingFiberHomEquiv _ _ p)

theorem exists_cylinder_composite [C.Quasicategory] (f g : V ⊗ I ⟶ C) {a c : C _⦋0⦌}
    (hf : intervalFace V 0 ≫ f = SSet.const a)
    (h : intervalFace V 1 ≫ f = intervalFace V 0 ≫ g)
    (hg : intervalFace V 1 ≫ g = SSet.const c) :
    ∃ k : V ⟶ cylinderMappingFiber a c, ComposesOver f g (prism(k)) := by
  obtain ⟨s, hs₂, hs₀⟩ := composeTriangle f g h
  let l := V ◁ stdSimplex.δ (1 : Fin 3) ≫ s
  have h₀ : SSet.ι₀ ≫ l = SSet.const a := by
    have eq : intervalFace V 0 ≫ V ◁ stdSimplex.δ (1 : Fin 3) =
        intervalFace V 0 ≫ V ◁ stdSimplex.δ (2 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [intervalFace]
      · simp only [Category.assoc, whiskerLeft_snd, intervalFace, lift_snd_assoc, SSet.const_comp]
        rfl
    change intervalFace V 0 ≫ V ◁ stdSimplex.δ (1 : Fin 3) ≫ s = _
    rw [← Category.assoc, eq, Category.assoc, hs₂, hf]
  have h₁ : SSet.ι₁ ≫ l = SSet.const c := by
    have eq : intervalFace V 1 ≫ V ◁ stdSimplex.δ (1 : Fin 3) =
        intervalFace V 1 ≫ V ◁ stdSimplex.δ (0 : Fin 3) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [intervalFace]
      · simp only [Category.assoc, whiskerLeft_snd, intervalFace, lift_snd_assoc, SSet.const_comp]
        rfl
    change intervalFace V 1 ≫ V ◁ stdSimplex.δ (1 : Fin 3) ≫ s = _
    rw [← Category.assoc, eq, Category.assoc, hs₀, hg]
  refine ⟨(cylinderMappingFiberHomEquiv a c).symm ⟨(β_ V I).inv ≫ l, ?_, ?_⟩,
    s, hs₂, hs₀, ?_⟩
  · rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, Iso.hom_inv_id_assoc, h₀]
  · rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, Iso.hom_inv_id_assoc, h₁]
  · rw [Equiv.apply_symm_apply]
    exact (Iso.hom_inv_id_assoc _ l).symm

private theorem prism_start {a b : C _⦋0⦌} (p : V ⟶ cylinderMappingFiber a b) :
    intervalFace V 0 ≫ (prism(p)) = SSet.const a := by
  change SSet.ι₀ ≫ (prism(p)) = _
  rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
  exact (cylinderMappingFiberHomEquiv a b p).property.1

private theorem prism_end {a b : C _⦋0⦌} (p : V ⟶ cylinderMappingFiber a b) :
    intervalFace V 1 ≫ (prism(p)) = SSet.const b := by
  change SSet.ι₁ ≫ (prism(p)) = _
  rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint]
  exact (cylinderMappingFiberHomEquiv a b p).property.2

namespace ProductAdjointFamily

variable [C.Quasicategory] {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
    (h : U ⊗ I ⟶ C) {b w : C _⦋0⦌}
    (hb : intervalFace U 0 ≫ h = SSet.const b) (hw : intervalFace U 1 ≫ h = SSet.const w)
    (a : C _⦋0⦌) {x : C _⦋0⦌} (ev : C.Edge (mul.app (op ⦋0⦌) (a, w)) x)
    (e : C.Edge a ((F.exponential x).app (op ⦋0⦌) (opObjEquiv.symm w)))
    (he : F.Transposes x w a ev.edge e.edge)

include hb hw he in
/-- For *any* family `p` representing evaluation after multiplication, a
map `q` to the cylinder mapping space represents its transpose along `tgt`
exactly when it represents the composite with `e` along `src`. -/
theorem transpose_composesOver_iff
    (p : U ⟶ cylinderMappingFiber (mul.app (op ⦋0⦌) (a, b)) x)
    (hp : ComposesOver (h ≫ leftMultiplication mul a)
      (snd U I ≫ SSet.yonedaEquiv.symm ev.edge) (prism(p)))
    (q : T U ⟶ cylinderMappingFiber a ((F.rightAtVertex b).app (op ⦋0⦌) x)) :
    ComposesOver (snd (T U) I ≫ SSet.yonedaEquiv.symm (F.pairedUnitEdge a b).edge)
      ((tgt U ▷ I) ≫ (prism(p)) ≫ F.rightAtVertex b) (prism(q)) ↔
    ComposesOver (snd (T U) I ≫ SSet.yonedaEquiv.symm e.edge)
      ((src U ▷ I) ≫ reversedArrow h ≫ F.exponential x) (prism(q)) := by
  let R := F.rightAtVertex b
  let d := constantDiagrams (T U) C
  let P := diagramEdge ((tgt U ▷ I) ≫ (prism(p)) ≫ R)
    (x := R.app (op ⦋0⦌) (mul.app (op ⦋0⦌) (a, b))) (y := R.app (op ⦋0⦌) x)
    (by rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc,
      ← Category.assoc (intervalFace U 0), prism_start, SSet.const_comp, SSet.comp_const])
    (by rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc,
      ← Category.assoc (intervalFace U 1), prism_end, SSet.const_comp, SSet.comp_const])
  let Q := diagramEdge (prism(q)) (prism_start q) (prism_end q)
  have hp' := hp.whisker (tgt U) R
  rw [Category.assoc h, Category.assoc (snd U I), ← Category.assoc (tgt U ▷ _) (snd _ _),
    whiskerRight_snd] at hp'
  have hP := (comp_iff (F.productAction h hb hw a) ((ev.map R).map d) P
    (F := (tgt U ▷ I) ≫ h ≫ leftMultiplication mul a ≫ R)
    (G := snd (T U) I ≫ SSet.yonedaEquiv.symm ev.edge ≫ R)
    (K := (tgt U ▷ I) ≫ (prism(p)) ≫ R)
    (Equiv.symm_apply_apply _ _).symm
    (by rw [curry_constantDiagrams, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp]; rfl)
    (Equiv.symm_apply_apply _ _).symm).1 hp'
  rw [comp_iff ((F.pairedUnitEdge a b).map d) P Q
        (by rw [curry_constantDiagrams, SSet.yonedaEquiv_symm_comp]; rfl)
        (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm,
      comp_iff ((e.ofEq rfl (F.exponential_app_vertex x w)).map d)
        (F.exponentAction h hb hw x) Q
        (by rw [curry_constantDiagrams, SSet.yonedaEquiv_symm_comp]; rfl)
        (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm,
      ← hP, F.transpose_diagonals h hb hw a ev e he]

omit [C.Quasicategory] in
private theorem const_edge_start {y z : C _⦋0⦌} (v : C.Edge y z) :
    intervalFace U 0 ≫ snd U I ≫ SSet.yonedaEquiv.symm v.edge = SSet.const y := by
  rw [intervalFace, lift_snd_assoc, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from U),
    Category.assoc, ← stdSimplex.δ_one_eq_const, v.δ_one_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

omit [C.Quasicategory] in
private theorem const_edge_end {y z : C _⦋0⦌} (v : C.Edge y z) :
    intervalFace U 1 ≫ snd U I ≫ SSet.yonedaEquiv.symm v.edge = SSet.const z := by
  rw [intervalFace, lift_snd_assoc, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from U),
    Category.assoc, ← stdSimplex.δ_zero_eq_const, v.δ_zero_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

include hb hw he in
/-- The two successive composites on cylinder mapping spaces can be chosen
on `U` itself. On the twisted parameter the second one, pulled back along
`tgt`, is also the composite of `e` with the exponential along `src`. -/
theorem exists_transpose_cylinders :
    ∃ (p : U ⟶ cylinderMappingFiber (mul.app (op ⦋0⦌) (a, b)) x)
      (q : U ⟶ cylinderMappingFiber a ((F.rightAtVertex b).app (op ⦋0⦌) x)),
    ComposesOver (h ≫ leftMultiplication mul a)
        (snd U I ≫ SSet.yonedaEquiv.symm ev.edge) (prism(p)) ∧
      ComposesOver (snd U I ≫ SSet.yonedaEquiv.symm (F.pairedUnitEdge a b).edge)
        ((prism(p)) ≫ F.rightAtVertex b) (prism(q)) ∧
      ComposesOver (snd (T U) I ≫ SSet.yonedaEquiv.symm e.edge)
        ((src U ▷ I) ≫ reversedArrow h ≫ F.exponential x) (prism(tgt U ≫ q)) := by
  obtain ⟨p, hp⟩ := exists_cylinder_composite (h ≫ leftMultiplication mul a)
    (snd U I ≫ SSet.yonedaEquiv.symm ev.edge)
    (a := mul.app (op ⦋0⦌) (a, b))
    (by rw [← Category.assoc, hb, SSet.const_comp, leftMultiplication_app])
    (by rw [← Category.assoc, hw, SSet.const_comp, leftMultiplication_app, const_edge_start])
    (const_edge_end ev)
  let η := F.pairedUnitEdge a b
  obtain ⟨q, hq⟩ := exists_cylinder_composite (snd U I ≫ SSet.yonedaEquiv.symm η.edge)
    ((prism(p)) ≫ F.rightAtVertex b) (const_edge_start η)
    (by rw [const_edge_end, ← Category.assoc, prism_start, SSet.const_comp])
    (c := (F.rightAtVertex b).app (op ⦋0⦌) x)
    (by rw [← Category.assoc, prism_end, SSet.const_comp])
  refine ⟨p, q, hp, hq, (F.transpose_composesOver_iff h hb hw a ev e he p hp _).mp ?_⟩
  have t := hq.whisker (tgt U) (𝟙 C)
  simp only [Category.comp_id, whiskerRight_snd_assoc] at t
  have eq : (prism(tgt U ≫ q)) = (tgt U ▷ I) ≫ (prism(q)) := by
    rw [cylinderMappingFiberHomEquiv_naturality, ← Category.assoc,
      ← Category.assoc]
    rfl
  rw [eq]
  exact t

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
