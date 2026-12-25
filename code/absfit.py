"""Empirical test: can max_d be written as h + sum_{k<=m} c_k |g_k| with h, g_k one-hidden-layer
(homogeneous: shared first layer relu(W1 x) of width w1, plus linear terms)?
Trains R restarts in parallel; reports the best relative RMS error on fresh test points.
Usage: python3 absfit.py d m [w1] [restarts] [steps]
"""
import sys, torch, math
torch.set_num_threads(8)
d, m = int(sys.argv[1]), int(sys.argv[2])
w1 = int(sys.argv[3]) if len(sys.argv) > 3 else 64
R = int(sys.argv[4]) if len(sys.argv) > 4 else 16
steps = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
torch.manual_seed(1000 * d + m)

def sphere(n):
    x = torch.randn(n, d)
    return x / x.norm(dim=1, keepdim=True)

P = {
    "W1": torch.randn(R, d, w1) / math.sqrt(d),
    "a": torch.randn(R, w1, 1) * 0.1, "la": torch.randn(R, d, 1) * 0.1,        # h
    "B": torch.randn(R, w1, m) / math.sqrt(w1), "lb": torch.randn(R, d, m) * 0.3,  # g_k
    "c": torch.ones(R, 1, m) * 0.5,
}
for v in P.values(): v.requires_grad_(True)

def model(x):                      # x: (n,d) -> (R,n)
    X = x.unsqueeze(0).expand(R, -1, -1)
    H = torch.relu(X @ P["W1"])    # (R,n,w1)
    h = (H @ P["a"] + X @ P["la"]).squeeze(-1)
    g = H @ P["B"] + X @ P["lb"]   # (R,n,m)
    return h + (g.abs() * P["c"]).sum(-1)

opt = torch.optim.Adam(P.values(), lr=3e-3)
sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, steps)
for it in range(steps):
    x = sphere(4096)
    err = model(x) - x.max(1).values
    loss = (err ** 2).mean(1)
    opt.zero_grad(); loss.sum().backward(); opt.step(); sched.step()

with torch.no_grad():
    x = sphere(200000); y = x.max(1).values
    rel = ((model(x) - y) ** 2).mean(1).sqrt() / y.pow(2).mean().sqrt()
    mx = (model(x) - y).abs().max(1).values
    best = rel.argmin()
print(f"d={d} m={m} w1={w1}: best relRMS {rel[best]:.2e}  maxerr {mx[best]:.2e}  "
      f"median relRMS {rel.median():.2e}")
